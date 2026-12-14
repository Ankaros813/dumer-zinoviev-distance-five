"""Reconstruct and check the Table 8 generator matrices using equation (1)."""

import argparse
import csv
import json
from functools import reduce
from operator import xor
from pathlib import Path


HERE = Path(__file__).resolve().parent
PARENT_LENGTH = 341
LENGTHS = range(132, 329, 2)
PUNCTURE_GENERATOR = 0xFA646E2F3CF476265F
WITNESS = {0: 1, 62: 3, 93: 3, 124: 3, 186: 2}
CONJUGATE = (0, 1, 3, 2)


def gf4_mul(a: int, b: int) -> int:
    """Use the encoding a0 + 2*a1 for a0 + a1*omega."""
    a0, a1 = a & 1, a >> 1
    b0, b1 = b & 1, b >> 1
    low = (a0 & b0) ^ (a1 & b1)
    high = (a0 & b1) ^ (a1 & b0) ^ (a1 & b1)
    return low | (high << 1)


PRODUCT = tuple(tuple(gf4_mul(a, b) for b in range(4)) for a in range(4))


def extension_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    """Multiply in GF(4)[z]/(z^5 + z^2 + 1), in ascending z order."""
    product = [0] * 9
    for i, left in enumerate(a):
        for j, right in enumerate(b):
            product[i + j] ^= PRODUCT[left][right]
    for degree in range(8, 4, -1):
        coefficient = product[degree]
        product[degree - 3] ^= coefficient
        product[degree - 5] ^= coefficient
    return tuple(product[:5])


def parent_columns() -> list[tuple[int, ...]]:
    """Return column j as the two coefficient blocks gamma^j and gamma^(-2j)."""
    one = (1, 0, 0, 0, 0)
    gamma = (2, 1, 1, 0, 0)
    powers = [one]
    for _ in range(1022):
        powers.append(extension_mul(powers[-1], gamma))
    if (len(set(powers)) != 1023 or (0, 0, 0, 0, 0) in powers
            or extension_mul(powers[-1], gamma) != one):
        raise ValueError("The extension calculation did not give order 1023.")
    return [powers[j] + powers[(-2 * j) % 1023] for j in range(PARENT_LENGTH)]


def binary_remainder(mask: int) -> int:
    divisor_degree = PUNCTURE_GENERATOR.bit_length()
    while mask.bit_length() >= divisor_degree:
        mask ^= PUNCTURE_GENERATOR << (mask.bit_length() - divisor_degree)
    return mask


def row_rank(rows: list[list[int]]) -> int:
    work = [row[:] for row in rows]
    rank = 0
    for j in range(len(work[0])):
        pivot = next((i for i in range(rank, len(work)) if work[i][j]), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        inverse = CONJUGATE[work[rank][j]]
        work[rank] = [PRODUCT[inverse][a] for a in work[rank]]
        for i in range(rank + 1, len(work)):
            coefficient = work[i][j]
            if coefficient:
                work[i] = [a ^ PRODUCT[coefficient][b] for a, b in zip(work[i], work[rank])]
        rank += 1
        if rank == len(work):
            break
    return rank


def hermitian(left: list[int], right: list[int]) -> int:
    return reduce(xor, (PRODUCT[a][CONJUGATE[b]] for a, b in zip(left, right)), 0)


def read_masks() -> list[tuple[int, int]]:
    with (HERE / "table8_masks.csv").open(encoding="ascii", newline="") as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != ["n", "mask_hex"]:
            raise ValueError("Expected the Table 8 columns n and mask_hex.")
        masks = [(int(row["n"]), int(row["mask_hex"], 16)) for row in reader]
    if [n for n, _ in masks] != list(LENGTHS):
        raise ValueError("Table 8 must contain each even length from 132 to 328 in order.")
    return masks


def generate() -> dict[Path, str]:
    parent = parent_columns()
    outputs: dict[Path, str] = {}
    columns_by_length = {}
    for n, mask in read_masks():
        if (mask <= 0 or mask.bit_length() > PARENT_LENGTH
                or mask.bit_count() != n or binary_remainder(mask)):
            raise ValueError(f"Invalid Table 8 mask at n={n}.")
        columns = [j for j in range(PARENT_LENGTH) if mask >> j & 1]
        if not WITNESS.keys() <= set(columns):
            raise ValueError(f"The mask at n={n} omits a witness coordinate.")
        rows = [[parent[j][i] for j in columns] for i in range(10)]
        if row_rank(rows) != 10:
            raise ValueError(f"The matrix at n={n} does not have rank ten.")
        if any(hermitian(left, right) for left in rows for right in rows):
            raise ValueError(f"The matrix at n={n} has a nonzero Hermitian Gram entry.")
        witness = [WITNESS.get(j, 0) for j in columns]
        if any(hermitian(row, witness) for row in rows):
            raise ValueError(f"The common witness at n={n} is not Hermitian-orthogonal.")
        if n == 244:
            example = (
                "12331303", "01002103", "01111110", "00012013", "00112131",
                "10211003", "02031133", "02121320", "00212021", "03311310",
            )
            first_eight = tuple("".join(map(str, row[:8])) for row in rows)
            if columns[:8] != [0, 1, 2, 4, 5, 8, 9, 12] or first_eight != example:
                raise ValueError("The n=244 calculation disagrees with the Appendix A example.")
        columns_by_length[n] = columns
        outputs[HERE / "generator_matrices" / f"H_{n}.csv"] = "".join(
            ",".join(map(str, row)) + "\n" for row in rows
        )
    index = [f'  "{n}": {json.dumps(columns)}' for n, columns in columns_by_length.items()]
    outputs[HERE / "retained_columns.json"] = "{\n" + ",\n".join(index) + "\n}\n"
    return outputs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="check the distributed outputs (default)")
    mode.add_argument("--write", action="store_true", help="regenerate the distributed outputs")
    args = parser.parse_args()
    try:
        outputs = generate()
        if args.write:
            for path, content in outputs.items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content, encoding="ascii", newline="\n")
        else:
            expected = {path for path in outputs if path.suffix == ".csv"}
            actual = set((HERE / "generator_matrices").glob("H_*.csv"))
            if actual != expected:
                raise ValueError(f"Expected {len(expected)} generator CSV files, found {len(actual)}.")
            for path, content in outputs.items():
                if path.read_text(encoding="ascii") != content:
                    raise ValueError(f"Unexpected contents: {path.relative_to(HERE)}")
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    print("Verified 99 Table 8 matrices and their retained columns (n = 132, 134, ..., 328).")


if __name__ == "__main__":
    main()
