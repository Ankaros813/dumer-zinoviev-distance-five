import Mathlib

/-! # Pure binary stabilizer codes

This is a self-contained verification file. The prerequisite sections contain the
definitions and certificates used by the results in the final section.
-/

/-! ## Prerequisite: Hermitian puncturing -/

/-! Hermitian duality, coordinate projection and preservation of distance (Proposition 3.1). -/

namespace DumerZinovievDistanceFive.StabilizerCodes.Model

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option maxRecDepth 1800

section Puncturing

variable {K : Type*} [Field K] [DecidableEq K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Hamming weight, defined on the coordinate type of the word. -/
def weight (x : ι → K) : ℕ := (univ.filter fun j => x j ≠ 0).card

/-- Coordinate projection as a linear map, with coordinates indexed by the retained set. -/
def restrict (T : Finset ι) : (ι → K) →ₗ[K] (T → K) where
  toFun x j := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend a word on the retained coordinates by zeros. -/
def extend (T : Finset ι) (x : T → K) (j : ι) : K :=
  if h : j ∈ T then x ⟨j, h⟩ else 0

def hermitian (σ : K →+* K) (x y : ι → K) : K := ∑ j, x j * σ (y j)

def IsDualWord (σ : K →+* K) (C : Submodule K (ι → K)) (y : ι → K) : Prop :=
  ∀ x ∈ C, hermitian σ x y = 0

/-- Proposition 3.1, in the Hermitian label-space formulation. The quaternary
case uses the Frobenius conjugation on GF(4). -/
theorem puncturing_preserves_distance
    (σ : K →+* K) (C : Submodule K (ι → K)) (T : Finset ι) (Δ δ : ℕ)
    (hδ : 0 < δ)
    (hGap : Fintype.card ι - T.card + δ < Δ)
    (hRate : 2 * Module.finrank K C < T.card)
    (hParent : ∀ x ∈ C, x ≠ 0 → Δ ≤ weight x)
    (hDual : ∀ y, IsDualWord σ C y → y ≠ 0 → δ ≤ weight y)
    (hOrth : ∀ x ∈ C, ∀ y ∈ C, hermitian σ (restrict T x) (restrict T y) = 0)
    (v : ι → K) (hv : IsDualWord σ C v) (hw : weight v = δ)
    (hKeep : ∀ j, v j ≠ 0 → j ∈ T) :
    let D := C.map (restrict T)
    Module.finrank K D = Module.finrank K C ∧
    0 < T.card - 2 * Module.finrank K D ∧
    (∀ x ∈ D, IsDualWord σ D x) ∧
    (∀ y, IsDualWord σ D y → y ≠ 0 → δ ≤ weight y) ∧
    IsDualWord σ D (restrict T v) ∧ weight (restrict T v) = δ ∧ restrict T v ∉ D := by
  classical
  have cardRestrict (x : ι → K) :
      weight (restrict T x) = (T.filter fun j => x j ≠ 0).card := by
    unfold weight
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      exact mem_filter.mpr ⟨j.property, (mem_filter.mp hj).2⟩
    · intro j _ k _ heq
      exact Subtype.ext heq
    · intro j hj
      exact ⟨⟨j, (mem_filter.mp hj).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩
  have loss (x : ι → K) : weight x ≤ weight (restrict T x) + (Fintype.card ι - T.card) := by
    rw [cardRestrict]
    have hs : univ.filter (fun j => x j ≠ 0) ⊆ (T.filter fun j => x j ≠ 0) ∪ Tᶜ := by
      intro j hj
      by_cases ht : j ∈ T
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, (mem_filter.mp hj).2⟩)
      · exact mem_union_right _ (mem_compl.mpr ht)
    exact (card_le_card hs).trans (by
      rw [← card_compl T]
      exact card_union_le _ _)
  have extend_weight (y : T → K) : weight (extend T y) = weight y := by
    have hfilter : univ.filter (fun j => extend T y j ≠ 0) =
        T.filter (fun j => extend T y j ≠ 0) := by
      ext j
      by_cases hj : j ∈ T <;> simp [extend, hj]
    have hRestrict : restrict T (extend T y) = y := by
      ext j
      simp [restrict, extend, j.property]
    calc
      weight (extend T y) = (T.filter fun j => extend T y j ≠ 0).card :=
        congrArg Finset.card hfilter
      _ = weight (restrict T (extend T y)) := (cardRestrict _).symm
      _ = weight y := congrArg weight hRestrict
  have pairing (x : ι → K) (y : T → K) :
      hermitian σ x (extend T y) = hermitian σ (restrict T x) y := by
    unfold hermitian
    have heq :
        (∑ j ∈ univ, x j * σ (extend T y j)) = ∑ j ∈ T, x j * σ (extend T y j) := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro j _ hj
      simp [extend, hj]
    rw [heq, ← Finset.sum_attach T]
    apply Finset.sum_congr rfl
    intro j _
    simp [restrict, extend, j.property]
  have weightNonzero {α : Type} [Fintype α] (x : α → K) :
      x = 0 ↔ weight x = 0 := by
    constructor
    · rintro rfl
      simp [weight]
    · intro hx
      ext j
      by_contra hj
      have hm : j ∈ univ.filter (fun i => x i ≠ 0) := mem_filter.mpr ⟨mem_univ _, hj⟩
      have hz := Finset.card_pos.mpr ⟨j, hm⟩
      exact (Nat.ne_of_gt hz) hx
  have dim :
      Module.finrank K (C.map (restrict T)) = Module.finrank K C := by
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro x hx
    rw [LinearMap.mem_ker] at hx
    change restrict T x.val = 0 at hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hn
    have hs := loss x.val
    have hp := hParent x.val x.property hn
    rw [hx, (weightNonzero (0 : T → K)).mp rfl] at hs
    omega
  have vExtend : extend T (restrict T v) = v := by
    funext j
    by_cases hj : j ∈ T
    · simp [extend, restrict, hj]
    · have hz : v j = 0 := by
        by_contra hne
        exact hj (hKeep j hne)
      simp [extend, hj, hz]
  have vWeight : weight (restrict T v) = δ := by
    rw [← extend_weight, vExtend, hw]
  refine ⟨dim, by rw [dim]; omega, ?_, ?_, ?_, vWeight, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact hOrth x hx y hy
  · intro y hy hne
    have he : IsDualWord σ C (extend T y) := fun x hx =>
      (pairing x y).trans (hy _ ⟨x, hx, rfl⟩)
    have hn : extend T y ≠ 0 := by
      intro hzero
      apply hne
      apply (weightNonzero y).mpr
      rw [← extend_weight, hzero]
      exact (weightNonzero (0 : ι → K)).mp rfl
    simpa only [extend_weight] using hDual _ he hn
  · rintro _ ⟨x, hx, rfl⟩
    rw [← pairing, vExtend]
    exact hv x hx
  · rintro ⟨x, hx, heq⟩
    have hn : x ≠ 0 := by
      rintro rfl
      have hz : weight (restrict T v) = 0 := by
        rw [← heq, map_zero]
        exact (weightNonzero (0 : T → K)).mp rfl
      omega
    have hs := loss x
    have hp := hParent x hx hn
    rw [heq, vWeight] at hs
    omega

end Puncturing

end DumerZinovievDistanceFive.StabilizerCodes.Model

/-! ## Prerequisite: the quaternary parent -/

/-! The quaternary parent code, finite-field model, rank and distance (Section 2.1). -/

namespace DumerZinovievDistanceFive.StabilizerCodes.Model

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option maxRecDepth 1800

section Parent

abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1

instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨by decide⟩

def omega4 : F4 := ⟨0, 1⟩

def conjugate : F4 →+* F4 where
  toFun x := ⟨x.re + x.im, x.im⟩
  map_one' := by decide
  map_zero' := by decide
  map_add' := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    exact (by decide : ∀ a b c d : ZMod 2,
      (⟨(⟨a,b⟩ + ⟨c,d⟩ : F4).re + (⟨a,b⟩ + ⟨c,d⟩ : F4).im,
        (⟨a,b⟩ + ⟨c,d⟩ : F4).im⟩ : F4) = ⟨a+b,b⟩ + ⟨c+d,d⟩) a b c d
  map_mul' := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    exact (by decide : ∀ a b c d : ZMod 2,
      (⟨(⟨a,b⟩ * ⟨c,d⟩ : F4).re + (⟨a,b⟩ * ⟨c,d⟩ : F4).im,
        (⟨a,b⟩ * ⟨c,d⟩ : F4).im⟩ : F4) = ⟨a+b,b⟩ * ⟨c+d,d⟩) a b c d

/-- Multiplication by z in the basis of equation (1), where z⁵ = z² + 1. -/
def mulZ (a : Fin 5 → F4) : Fin 5 → F4 :=
  ![a 4, a 0, a 1 + a 4, a 2, a 3]

/-- Multiplication by γ = z + z² + ω in the z-basis. -/
def gammaStep (a : Fin 5 → F4) : Fin 5 → F4 :=
  let za := mulZ a
  let next := fun i => za i + mulZ za i + omega4 * a i
  ![next 0, next 1, next 2, next 3, next 4]

/-- Powers of γ = z + z² + ω, with coefficients in the z-basis. -/
def gammaPowers : Array (Fin 5 → F4) := Id.run do
  let mut powers := #[(![1, 0, 0, 0, 0] : Fin 5 → F4)]
  for _ in [0:1022] do
    let a := powers.back!
    let za := mulZ a
    let next := fun i => za i + mulZ za i + omega4 * a i
    powers := powers.push ![next 0, next 1, next 2, next 3, next 4]
  return powers

def extensionCoordinateNumber (a : Fin 5 → F4) : ℕ :=
  ∑ i, 4 ^ i.val * ((a i).re.val + 2 * (a i).im.val)

/-- The powers of γ visit all 1023 nonzero coordinate words and return to one. -/
theorem parent_power_cycle :
    let coordinates := gammaPowers.toList.map extensionCoordinateNumber
    coordinates.length = 1023 ∧ 0 ∉ coordinates ∧ coordinates.Nodup ∧
    (∀ i : Fin 5,
      let a := gammaPowers[1022]!
      mulZ a i + mulZ (mulZ a) i + omega4 * a i = (![1,0,0,0,0] : Fin 5 → F4) i) := by
  native_decide

def parentH : Matrix (Fin 10) (Fin 341) F4 := fun i j =>
  let k : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  if i.val < 5 then gammaPowers[j.val]! k
  else gammaPowers[(1023 - 2 * j.val) % 1023]! k

def parentEncode : (Fin 10 → F4) →ₗ[F4] (Fin 341 → F4) where
  toFun a j := ∑ i, a i * parentH i j
  map_add' a b := by
    funext j
    change (∑ i, (a i + b i) * parentH i j) = _
    simp only [add_mul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c a := by
    funext j
    change (∑ i, (c * a i) * parentH i j) = c * ∑ i, a i * parentH i j
    simp only [mul_assoc, Finset.mul_sum]

def parentCode := LinearMap.range parentEncode

instance : Fintype F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun q => (q.re, q.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Polynomial in
/-- The monic extension polynomial used to define the field in Section 2.1. -/
theorem extension_irreducible : Irreducible (X ^ 5 + X ^ 2 + 1 : F4[X]) := by
  let p : F4[X] := X ^ 5 + X ^ 2 + 1
  have hpDegree : p.natDegree = 5 := by
    dsimp [p]
    compute_degree <;> norm_num
  have hpMonic : p.Monic := by
    rw [Monic, ← coeff_natDegree, hpDegree]
    simp [p, coeff_X_pow, coeff_one]
  have hpNe : p ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hpDegree
    omega
  apply (hpMonic.irreducible_iff_lt_natDegree_lt hpNe).2
  intro q hq hQ hDiv
  have hRange : q.natDegree = 1 ∨ q.natDegree = 2 := by
    rw [hpDegree, Finset.mem_Ioc] at hQ
    omega
  rcases hRange with hQ | hQ
  · let a := q.coeff 0
    have hOne := hq.coeff_natDegree
    rw [hQ] at hOne
    have hRep : q = X + C a := by
      rw [q.as_sum_range_C_mul_X_pow' (show q.natDegree < 2 by omega)]
      simp [Finset.sum_range_succ, hOne, a, add_comm]
    have hChar : ∀ a : F4, a + a = 0 := by decide
    obtain ⟨b, hb⟩ := hDiv
    have hEval := congrArg (eval a) hb
    have hz : a ^ 5 + a ^ 2 + 1 = 0 := by
      simpa [p, hRep, hChar a] using hEval
    exact (show ∀ a : F4, a ^ 5 + a ^ 2 + 1 ≠ 0 by decide) a hz
  · let a := q.coeff 1
    let b := q.coeff 0
    have hOne := hq.coeff_natDegree
    rw [hQ] at hOne
    have hRep : q = X ^ 2 + C a * X + C b := by
      rw [q.as_sum_range_C_mul_X_pow' (show q.natDegree < 3 by omega)]
      simp [Finset.sum_range_succ, hOne, a, b]
      ring
    let quotient : F4[X] := X ^ 3 + C a * X ^ 2 + C (a ^ 2 + b) * X + C (a ^ 3 + 1)
    let r : F4[X] := C (a ^ 4 + a + a ^ 2 * b + b ^ 2) * X + C (a ^ 3 * b + b + 1)
    have hChar : (2 : F4[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : F4 →+* F4[X])
        (show (2 : F4) = 0 by decide)
    have hDivR : q ∣ r := by
      have hIdentity : p + q * quotient = r := by
        rw [hRep]
        dsimp [p, quotient, r]
        simp only [map_add, map_mul, map_pow, map_one]
        linear_combination hChar *
          (X ^ 5 + C a * X ^ 4 + (C a ^ 2 + C b) * X ^ 3 +
            (C a ^ 3 + C a * C b + 1) * X ^ 2)
      rw [← hIdentity]
      exact dvd_add hDiv (dvd_mul_right q quotient)
    have hNonzero : r ≠ 0 := by
      intro h
      have h₁ := congrArg (fun f : F4[X] => f.coeff 1) h
      have h₀ := congrArg (fun f : F4[X] => f.coeff 0) h
      simp only [r, coeff_add, coeff_C_mul_X, coeff_C, coeff_zero,
        if_neg (by decide : (0 : ℕ) ≠ 1), if_neg (by decide : (1 : ℕ) ≠ 0),
        zero_add, add_zero] at h₁ h₀
      exact (show ∀ a b : F4,
        ¬(a ^ 4 + a + a ^ 2 * b + b ^ 2 = 0 ∧ a ^ 3 * b + b + 1 = 0) by decide)
        a b ⟨h₁, h₀⟩
    have hDegree : r.natDegree ≤ 1 := by
      dsimp [r]
      compute_degree
    have h := natDegree_le_of_dvd hDivR hNonzero
    omega

open Polynomial in
set_option maxHeartbeats 750000 in
/-- The power recurrence used in (1) computes powers of the stated element of E. -/
theorem parent_field_model :
    let f : F4[X] := X ^ 5 + X ^ 2 + 1
    let z := AdjoinRoot.root f
    let γ := z + z ^ 2 + AdjoinRoot.of f omega4
    ∃ coordinates : (Fin 5 → F4) ≃ₗ[F4] AdjoinRoot f,
      (∀ a, coordinates a = ∑ i : Fin 5, AdjoinRoot.of f (a i) * z ^ i.val) ∧
      ∀ k : ℕ, coordinates ((gammaStep^[k]) (![1,0,0,0,0] : Fin 5 → F4)) = γ ^ k := by
  let f : F4[X] := X ^ 5 + X ^ 2 + 1
  let z := AdjoinRoot.root f
  let γ := z + z ^ 2 + AdjoinRoot.of f omega4
  let start : Fin 5 → F4 := ![1,0,0,0,0]
  have hDegree : f.natDegree = 5 := by
    dsimp [f]
    compute_degree <;> norm_num
  have hMonic : f.Monic := by
    rw [Monic, ← coeff_natDegree, hDegree]
    simp [f, coeff_X_pow, coeff_one]
  let p := AdjoinRoot.powerBasis' hMonic
  let b := p.basis.reindex (finCongr hDegree)
  let coordinates := b.equivFun.symm
  have hEval (a : Fin 5 → F4) :
      coordinates a = ∑ i : Fin 5, AdjoinRoot.of f (a i) * z ^ i.val := by
    change b.equivFun.symm a = _
    rw [Module.Basis.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def]
    simp only [b, Module.Basis.reindex_apply, p.basis_eq_pow]
    rfl
  have hTwo : (2 : AdjoinRoot f) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.of f)
      (show (2 : F4) = 0 by decide)
  have hRoot : z ^ 5 = z ^ 2 + 1 := by
    have hz : z ^ 5 + z ^ 2 + 1 = 0 := by
      simpa only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, z] using AdjoinRoot.eval₂_root f
    linear_combination hz - hTwo * (z ^ 2 + 1)
  have hShift (a : Fin 5 → F4) : coordinates (mulZ a) = coordinates a * z := by
    simp only [hEval, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero,
      mulZ, Matrix.cons_val_zero, Matrix.cons_val_succ, map_add]
    norm_num
    simp only [show (2 : Fin 4).succ = (3 : Fin 5) from rfl,
      show (2 : Fin 3).succ.succ = (4 : Fin 5) from rfl]
    linear_combination -(AdjoinRoot.of f (a 4)) * hRoot
  have hStep (a : Fin 5 → F4) : coordinates (gammaStep a) = coordinates a * γ := by
    have hRepr : gammaStep a = mulZ a + mulZ (mulZ a) + omega4 • a := by
      funext i
      fin_cases i <;> rfl
    rw [hRepr, map_add, map_add, hShift, hShift, hShift, map_smul, Algebra.smul_def]
    change _ * _ + _ * _ * _ + AdjoinRoot.of f omega4 * _ = _ * _
    dsimp [γ]
    ring
  have hPow (k : ℕ) : coordinates ((gammaStep^[k]) start) = γ ^ k := by
    induction k with
    | zero => simp [hEval, start, Fin.sum_univ_succ]
    | succ k ih => rw [Function.iterate_succ_apply', hStep, ih, pow_succ]
  exact ⟨coordinates, hEval, hPow⟩

def quaternaryFromBits (re im : Bool) : F4 :=
  ⟨(re.toNat : ZMod 2), (im.toNat : ZMod 2)⟩

def digitValue (d : Fin 4) : F4 :=
  quaternaryFromBits (d.val.testBit 0) (d.val.testBit 1)

def halfDigit (k : Fin 1024) (i : Fin 5) : Fin 4 :=
  Fin.ofNat 4 (k.val / 4 ^ i.val)

def halfCoefficients (k : Fin 1024) (i : Fin 5) : F4 :=
  digitValue (halfDigit k i)

def halfIndex (a : Fin 5 → F4) : Fin 1024 :=
  Fin.ofNat 1024 (∑ i, (4 ^ i.val) * ((a i).re.val + 2 * (a i).im.val))

def halfWord (second : Bool) (k : Fin 1024) (j : Fin 341) : F4 :=
  ∑ i : Fin 5, halfCoefficients k i *
    parentH (if second then Fin.natAdd 5 i else Fin.castAdd 5 i) j

def packBits (p : Fin 341 → Bool) : BitVec 341 :=
  (BitVec.ofBoolListLE (List.ofFn p)).setWidth 341

def packWord (x : Fin 341 → F4) : BitVec 341 × BitVec 341 :=
  (packBits (fun j => (x j).re.val == 1), packBits (fun j => (x j).im.val == 1))

def packedAdd (x y : BitVec 341 × BitVec 341) : BitVec 341 × BitVec 341 :=
  (x.1 ^^^ y.1, x.2 ^^^ y.2)

def packedRows (second : Bool) : Array (Array (BitVec 341 × BitVec 341)) :=
  Array.ofFn fun i : Fin 5 => Array.ofFn fun d : Fin 4 =>
    packWord (fun j => digitValue d * parentH
      (if second then Fin.natAdd 5 i else Fin.castAdd 5 i) j)

def firstRows := packedRows false
def secondRows := packedRows true

def packedHalfRow (second : Bool) (i : Fin 5) (d : Fin 4) :
    BitVec 341 × BitVec 341 :=
  let rows := if second then secondRows else firstRows
  let row := rows[i.val]'(by cases second <;> simp [rows, firstRows, secondRows, packedRows])
  row[d.val]'(by cases second <;> simp [row, rows, firstRows, secondRows, packedRows])

def packedHalf (second : Bool) (a : Fin 1024) : BitVec 341 × BitVec 341 :=
  let row := fun i => packedHalfRow second i (halfDigit a i)
  packedAdd (row 0) (packedAdd (row 1) (packedAdd (row 2) (packedAdd (row 3) (row 4))))

def bytePopcounts : Array ℕ :=
  Array.ofFn fun i : Fin 256 => (BitVec.ofNat 8 i.val).cpop.toNat

def countBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
    bytePopcounts[n % 256]'(by simp only [bytePopcounts, Array.size_ofFn]; omega) +
      countBytes k (n / 256)

def combinedWeight (x y : BitVec 341 × BitVec 341) : ℕ :=
  countBytes 43 ((x.1 ^^^ y.1) ||| (x.2 ^^^ y.2)).toNat

def packedParentWeight (a b : Fin 1024) : ℕ :=
  combinedWeight (packedHalf false a) (packedHalf true b)

def packedHalfList (second : Bool) : List (Fin 1024 × (BitVec 341 × BitVec 341)) :=
  (List.finRange 1024).map fun a => (a, packedHalf second a)

def parentWeightCheck : Bool :=
  let left := packedHalfList false
  let right := packedHalfList true
  left.all (fun a => right.all (fun b =>
    decide (a.1 ≠ 0 ∨ b.1 ≠ 0 → 240 ≤ combinedWeight a.2 b.2)))

set_option maxHeartbeats 1000000 in
/-- The full parent has dimension ten and minimum nonzero weight 240.
The weight check enumerates two five-symbol halves using binary bit planes. -/
theorem parent_rank_and_distance :
    Module.finrank F4 parentCode = 10 ∧
    (∀ x ∈ parentCode, x ≠ 0 → 240 ≤ weight x) ∧
    ∃ x ∈ parentCode, weight x = 240 := by
  have hDecoded : ∀ a : Fin 5 → F4, halfCoefficients (halfIndex a) = a := by
    native_decide
  have hZeroHalf : halfCoefficients 0 = 0 := by
    have hz : ∀ i : Fin 5, halfCoefficients 0 i = 0 := by decide
    exact funext hz
  have hCheck : parentWeightCheck = true := by native_decide
  have hMin (a b : Fin 1024) (hne : a ≠ 0 ∨ b ≠ 0) : 240 ≤ packedParentWeight a b := by
    have ha : (a, packedHalf false a) ∈ packedHalfList false :=
      List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
    have hb : (b, packedHalf true b) ∈ packedHalfList true :=
      List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
    have hl := List.all_eq_true.mp hCheck _ ha
    exact (of_decide_eq_true (List.all_eq_true.mp hl _ hb)) hne
  have hPack (p : Fin 341 → Bool) (j : Fin 341) : (packBits p).getLsbD j.val = p j := by
    have hj : j.val < (List.ofFn p).length := by simpa only [List.length_ofFn] using j.isLt
    rw [packBits, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, getElem?_pos (List.ofFn p) j.val hj]
    simp only [j.isLt, decide_true, Bool.true_and, Option.getD_some, List.getElem_ofFn]
  have hBitAdd (x y : F4) :
      ((x + y).re.val == 1) = ((x.re.val == 1) ^^ (y.re.val == 1)) ∧
      ((x + y).im.val == 1) = ((x.im.val == 1) ^^ (y.im.val == 1)) := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    exact (by decide : ∀ a b c d : ZMod 2,
      ((((⟨a,b⟩ : F4) + ⟨c,d⟩).re.val == 1) = ((a.val == 1) ^^ (c.val == 1))) ∧
      ((((⟨a,b⟩ : F4) + ⟨c,d⟩).im.val == 1) = ((b.val == 1) ^^ (d.val == 1)))) a b c d
  have hPackAdd (x y : Fin 341 → F4) :
      packWord (x + y) = packedAdd (packWord x) (packWord y) := by
    apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · let j : Fin 341 := ⟨i, hi⟩
      change (packBits (fun t => ((x + y) t).re.val == 1)).getLsbD j.val =
        (packBits (fun t => (x t).re.val == 1) ^^^
          packBits (fun t => (y t).re.val == 1)).getLsbD j.val
      simp only [Pi.add_apply, BitVec.getLsbD_xor, hPack, (hBitAdd _ _).1]
    · let j : Fin 341 := ⟨i, hi⟩
      change (packBits (fun t => ((x + y) t).im.val == 1)).getLsbD j.val =
        (packBits (fun t => (x t).im.val == 1) ^^^
          packBits (fun t => (y t).im.val == 1)).getLsbD j.val
      simp only [Pi.add_apply, BitVec.getLsbD_xor, hPack, (hBitAdd _ _).2]
  have hFast (second : Bool) (a : Fin 1024) : packedHalf second a = packWord (halfWord second a) := by
    have hRow (i : Fin 5) : packedHalfRow second i (halfDigit a i) =
        packWord (fun j => halfCoefficients a i * parentH
          (if second then Fin.natAdd 5 i else Fin.castAdd 5 i) j) := by
      cases second <;> simp only [packedHalfRow, Bool.false_eq_true, if_false, if_true,
        firstRows, secondRows, packedRows, Array.getElem_ofFn, halfCoefficients]
    simp only [packedHalf, hRow, ← hPackAdd]
    apply congrArg packWord
    funext j
    have hFive (f : Fin 5 → F4) :
        (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl
    simp only [Pi.add_apply, halfWord, hFive]
  have hBits (x y : F4) :
      (((x.re.val == 1) ^^ (y.re.val == 1)) || ((x.im.val == 1) ^^ (y.im.val == 1))) =
        decide (x + y ≠ 0) := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    exact (by decide : ∀ a b c d : ZMod 2,
      (((a.val == 1) ^^ (c.val == 1)) || ((b.val == 1) ^^ (d.val == 1))) =
        decide ((⟨a,b⟩ : F4) + ⟨c,d⟩ ≠ 0)) a b c d
  have hPopRaw {w : ℕ} (x : BitVec w) (n : ℕ) :
      x.cpopNatRec n 0 = ∑ j ∈ Finset.range n, (x.getLsbD j).toNat := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, Finset.sum_range_succ]
      simp
  have hByte (x : ℕ) (k : ℕ) :
      countBytes (k + 1) x =
        (∑ i ∈ Finset.range 8, (x.testBit i).toNat) + countBytes k (x / 256) := by
    simp only [countBytes, bytePopcounts, Array.getElem_ofFn, BitVec.toNat_cpop,
      hPopRaw]
    apply congrArg (fun z : ℕ => z + countBytes k (x / 256))
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < 8 := Finset.mem_range.mp hi
    change ((BitVec.ofNat 8 (x % 256)).getLsbD i).toNat = _
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, hil, decide_true, Bool.true_and,
      show (256 : ℕ) = 2 ^ 8 by decide]
  have hCount (k x : ℕ) :
      countBytes k x = ∑ i ∈ Finset.range (8 * k), (x.testBit i).toNat := by
    induction k generalizing x with
    | zero => simp [countBytes]
    | succ k ih =>
      rw [hByte, ih, show 8 * (k + 1) = 8 + 8 * k by omega, Finset.sum_range_add]
      apply congrArg (fun z : ℕ => (∑ i ∈ Finset.range 8, (x.testBit i).toNat) + z)
      apply Finset.sum_congr rfl
      intro i _
      rw [show x / 256 = x >>> 8 by simp [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight]
  have hPop (x : BitVec 341) :
      countBytes 43 x.toNat = (∑ j : Fin 341, (x.getLsbD j.val).toNat) := by
    rw [hCount, show 8 * 43 = 341 + 3 by decide, Finset.sum_range_add]
    have hZero : (∑ i ∈ Finset.range 3, (x.toNat.testBit (341 + i)).toNat) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change (x.getLsbD (341 + i)).toNat = 0
      simp only [BitVec.getLsbD_of_ge x _ (show 341 ≤ 341 + i by omega), Bool.toNat_false]
    rw [hZero, add_zero]
    exact (Fin.sum_univ_eq_sum_range (fun j => (x.getLsbD j).toNat) 341).symm
  have hEncoding (a : Fin 10 → F4) (j : Fin 341) :
      parentEncode a j =
        halfWord false (halfIndex fun i => a (Fin.castAdd 5 i)) j +
        halfWord true (halfIndex fun i => a (Fin.natAdd 5 i)) j := by
    change (∑ i : Fin (5 + 5), a i * parentH i j) = _
    rw [Fin.sum_univ_add]
    simp only [halfWord, Bool.false_eq_true, if_false, if_true, hDecoded]
  have hWeight (a b : Fin 1024) : packedParentWeight a b =
      weight (fun j => halfWord false a j + halfWord true b j) := by
    let l := packedHalf false a
    let r := packedHalf true b
    let z := (l.1 ^^^ r.1) ||| (l.2 ^^^ r.2)
    change countBytes 43 z.toNat = _
    rw [hPop z]
    simp only [z, l, r, hFast, packWord, BitVec.getLsbD_or, BitVec.getLsbD_xor, hPack, hBits]
    rw [weight, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : halfWord false a j + halfWord true b j = 0 <;> simp [hj]
  have hPositive (a : Fin 10 → F4) (ha : a ≠ 0) : 240 ≤ weight (parentEncode a) := by
    let l := halfIndex fun i => a (Fin.castAdd 5 i)
    let r := halfIndex fun i => a (Fin.natAdd 5 i)
    have hn : l ≠ 0 ∨ r ≠ 0 := by
      by_contra h
      push_neg at h
      apply ha
      funext i
      refine Fin.addCases (m := 5) (n := 5) (fun j => ?_) (fun j => ?_) i
      · have hh := congrFun (hDecoded (fun j => a (Fin.castAdd 5 j))) j
        change halfCoefficients l j = _ at hh
        simpa [h.1, hZeroHalf] using hh.symm
      · have hh := congrFun (hDecoded (fun j => a (Fin.natAdd 5 j))) j
        change halfCoefficients r j = _ at hh
        simpa [h.2, hZeroHalf] using hh.symm
    have hh := hMin l r hn
    rw [hWeight] at hh
    have he : parentEncode a = fun j => halfWord false l j + halfWord true r j := funext (hEncoding a)
    simpa only [← he] using hh
  have hInjective : Function.Injective parentEncode := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro a ha
    rw [LinearMap.mem_ker] at ha
    rw [Submodule.mem_bot]
    by_contra hn
    have hp := hPositive a hn
    have hz : weight (0 : Fin 341 → F4) = 0 := by simp [weight]
    rw [ha, hz] at hp
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold parentCode
    rw [LinearMap.finrank_range_of_inj hInjective, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  · rintro _ ⟨a, rfl⟩ ha
    exact hPositive a (by rintro rfl; exact ha (map_zero _))
  · let l : Fin 1024 := 277
    let r : Fin 1024 := 1
    have hw : packedParentWeight 277 1 = 240 := by native_decide
    change packedParentWeight l r = 240 at hw
    let a : Fin 10 → F4 := Fin.append (halfCoefficients l) (halfCoefficients r)
    refine ⟨parentEncode a, ⟨a, rfl⟩, ?_⟩
    rw [hWeight] at hw
    have he (j : Fin 341) : parentEncode a j = halfWord false l j + halfWord true r j := by
      change (∑ i : Fin (5 + 5), a i * parentH i j) = _
      rw [Fin.sum_univ_add]
      simp only [a, halfWord, Bool.false_eq_true, if_false, if_true, Fin.append_left,
        Fin.append_right]
    have heq : (fun j => halfWord false l j + halfWord true r j) = parentEncode a :=
      (funext he).symm
    rwa [heq] at hw

def quaternarySymbols : List F4 := [1, omega4, omega4 ^ 2]

def sparseErrors : List (List (Fin 341 × F4)) :=
  [] :: ((List.finRange 341).flatMap fun i =>
    quaternarySymbols.map fun x => [(i, x)]) ++
    ((List.finRange 341).flatMap fun i =>
      (((List.finRange 341).filter (fun j => decide (i < j))).flatMap fun j =>
        quaternarySymbols.flatMap fun x =>
          quaternarySymbols.map fun y => [(i, x), (j, y)]))

def sparseWord (e : List (Fin 341 × F4)) (j : Fin 341) : F4 :=
  (e.map fun p => if p.1 = j then p.2 else 0).sum

def sparseSyndrome (e : List (Fin 341 × F4)) (i : Fin 10) : F4 :=
  (e.map fun p => parentH i p.1 * p.2).sum

def syndromeNumber (e : List (Fin 341 × F4)) : ℕ :=
  (List.finRange 10).foldl (fun n i =>
    let x := sparseSyndrome e i
    4 * n + 2 * x.im.val + x.re.val) 0

set_option maxHeartbeats 1000000 in
/-- The 522754 syndromes of errors of weight at most two are distinct.
This certifies the Hermitian dual distance lower bound in equation (2). -/
theorem parent_dual_distance :
    ∀ y, IsDualWord conjugate parentCode y → y ≠ 0 → 5 ≤ weight y := by
  have hSorted :
      ((sparseErrors.map syndromeNumber).mergeSort (fun a b => decide (a ≤ b))).SortedLT := by
    native_decide
  have hUnique : (sparseErrors.map syndromeNumber).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mp hSorted.nodup
  have hSymbols : ∀ x : F4, x ≠ 0 → x ∈ quaternarySymbols := by
    rintro ⟨a, b⟩
    exact (by decide : ∀ a b : ZMod 2, (⟨a,b⟩ : F4) ≠ 0 →
      (⟨a,b⟩ : F4) ∈ quaternarySymbols) a b
  have hRepresent (x : Fin 341 → F4) (h : weight x ≤ 2) :
      ∃ e ∈ sparseErrors, sparseWord e = x := by
    classical
    let S : Finset (Fin 341) := univ.filter fun i => x i ≠ 0
    have hcard : S.card ≤ 2 := h
    have hmem (j : Fin 341) : j ∈ S ↔ x j ≠ 0 := by simp [S]
    have hm2 (i j : Fin 341) (hij : i < j) (hs : S = {i, j}) :
        ∃ e ∈ sparseErrors, sparseWord e = x := by
      have hi : x i ∈ quaternarySymbols := hSymbols _ ((hmem i).mp (by simp [hs]))
      have hj : x j ∈ quaternarySymbols := hSymbols _ ((hmem j).mp (by simp [hs]))
      refine ⟨[(i, x i), (j, x j)], ?_, ?_⟩
      · simp only [sparseErrors, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_finRange, List.mem_filter, decide_eq_true_eq, true_and]
        exact Or.inr ⟨i, j, hij, x i, hi, x j, hj, rfl⟩
      · funext k
        by_cases hik : i = k
        · subst k
          simp [sparseWord, hij.ne.symm]
        by_cases hjk : j = k
        · subst k
          simp [sparseWord, hik]
        have hz : x k = 0 := by
          by_contra hn
          have hm := (hmem k).mpr hn
          simp [hs, Ne.symm hik, Ne.symm hjk] at hm
        simp [sparseWord, hik, hjk, hz]
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hz | ho | ht
    · refine ⟨[], by simp [sparseErrors], ?_⟩
      funext j
      by_contra hn
      have hj : j ∈ S := (hmem j).mpr (by simpa [sparseWord, eq_comm] using hn)
      have := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ho
      have hx : x i ∈ quaternarySymbols := hSymbols _ ((hmem i).mp (by simp [hi]))
      refine ⟨[(i, x i)], ?_, ?_⟩
      · simp only [sparseErrors, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨i, x i, hx, rfl⟩)
      · funext j
        by_cases hij : i = j
        · subst j
          simp [sparseWord]
        have hz : x j = 0 := by
          by_contra hn
          have hm := (hmem j).mpr hn
          simp [hi, Ne.symm hij] at hm
        simp [sparseWord, hij, hz]
    · obtain ⟨i, j, hne, hs⟩ := Finset.card_eq_two.mp ht
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hm2 i j hij hs
      · exact hm2 j i hji (by rw [hs, Finset.pair_comm])
  have hSum (e) (i : Fin 10) :
      sparseSyndrome e i = ∑ j, parentH i j * sparseWord e j := by
    induction e with
    | nil => simp [sparseSyndrome, sparseWord]
    | cons p e ih =>
      simp only [sparseSyndrome, List.map_cons, List.sum_cons, sparseWord] at ih ⊢
      simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [ih]
  intro y hy hne
  by_contra hdist
  let w : Fin 341 → F4 := fun j => conjugate (y j)
  have hInvolution (x : F4) : conjugate (conjugate x) = x := by
    rcases x with ⟨a,b⟩
    exact (by decide : ∀ a b : ZMod 2, conjugate (conjugate ⟨a,b⟩) = ⟨a,b⟩) a b
  have hwz (j : Fin 341) : w j = 0 ↔ y j = 0 := by
    change conjugate (y j) = 0 ↔ _
    exact ⟨fun h => by simpa [hInvolution] using congrArg conjugate h, fun h => by simp [h]⟩
  let S := univ.filter fun j : Fin 341 => w j ≠ 0
  have hS : S.card = weight y := by simp [S, weight, hwz]
  let k := min 2 S.card
  obtain ⟨A, hAS, hA⟩ := Finset.exists_subset_card_eq (s := S) (n := k) (by simp [k])
  let B := S \ A
  let u : Fin 341 → F4 := fun j => if j ∈ A then w j else 0
  let v : Fin 341 → F4 := fun j => if j ∈ B then w j else 0
  have hPosWeight (j) (h : j ∈ S) : w j ≠ 0 := (Finset.mem_filter.mp h).2
  have hWu : weight u = A.card := by
    unfold weight
    apply congrArg Finset.card
    ext j
    by_cases h : j ∈ A
    · simp [u, h, hPosWeight j (hAS h)]
    · simp [u, h]
  have hWv : weight v = B.card := by
    unfold weight
    apply congrArg Finset.card
    ext j
    by_cases h : j ∈ B
    · simp [v, h, hPosWeight j (Finset.mem_sdiff.mp h).1]
    · simp [v, h]
  obtain ⟨e, he, hre⟩ := hRepresent u (by rw [hWu, hA]; exact Nat.min_le_left _ _)
  obtain ⟨f, hf, hrf⟩ := hRepresent v (by
    rw [hWv, Finset.card_sdiff_of_subset hAS, hA]
    dsimp [k]
    omega)
  have hAdd : u + v = w := by
    funext j
    change u j + v j = w j
    by_cases ha : j ∈ A
    · simp [u, v, B, ha]
    by_cases hs : j ∈ S
    · simp [u, v, B, ha, hs]
    have hz : w j = 0 := by simpa [S] using hs
    simp [u, v, B, ha, hs, hz]
  have hSynd (i : Fin 10) : (∑ j, parentH i j * w j) = 0 := by
    have hh : (parentEncode ((Pi.single i (1 : F4) : Fin 10 → F4))) = fun j => parentH i j := by
      funext j
      change (∑ l, (Pi.single i (1 : F4) : Fin 10 → F4) l * parentH l j) = _
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, one_mul]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_mul]
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    exact hy _ ⟨_, hh⟩
  have hEqual : sparseSyndrome e = sparseSyndrome f := by
    funext i
    rw [hSum, hSum, hre, hrf]
    have hz := hSynd i
    rw [← hAdd] at hz
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at hz
    have hChar (c : F4) : -c = c := by
      rcases c with ⟨a,b⟩
      exact (by decide : ∀ a b : ZMod 2, -(⟨a,b⟩ : F4) = ⟨a,b⟩) a b
    rw [← hChar (∑ j, parentH i j * v j)]
    exact eq_neg_of_add_eq_zero_left hz
  have hnum : syndromeNumber e = syndromeNumber f := by
    unfold syndromeNumber
    simp only [hEqual]
  have hef := List.inj_on_of_nodup_map hUnique he hf hnum
  have huv : u = v := by rw [← hre, hef, hrf]
  apply hne
  funext j
  have hw : w j = 0 := by
    have ha := congrFun hAdd j
    rw [huv] at ha
    change v j + v j = w j at ha
    have hz (c : F4) : c + c = 0 := by
      rcases c with ⟨a,b⟩
      exact (by decide : ∀ a b : ZMod 2, (⟨a,b⟩ : F4) + ⟨a,b⟩ = 0) a b
    rw [hz] at ha
    exact ha.symm
  exact (hwz j).mp hw

def retained (m : ℕ) : Finset (Fin 341) := univ.filter fun j => m.testBit j.val

def commonCoordinates : List (Fin 341) := [0, 62, 93, 124, 186]

/-- The common Hermitian-dual witness in equation (6). -/
def commonWitness (j : Fin 341) : F4 :=
  if j = 0 then 1
  else if j = 62 ∨ j = 93 ∨ j = 124 then omega4 ^ 2
  else if j = 186 then omega4 else 0

/-- A retained set is admissible if its Hermitian Gram matrix vanishes. -/
abbrev IsAdmissible (T : Finset (Fin 341)) : Prop :=
  ∀ i l : Fin 10, (∑ j ∈ T, parentH i j * conjugate (parentH l j)) = 0

end Parent

end DumerZinovievDistanceFive.StabilizerCodes.Model

namespace DumerZinovievDistanceFive.StabilizerCodes

open DumerZinovievDistanceFive.StabilizerCodes.Model Polynomial
open Finset hiding restrict
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500

set_option maxHeartbeats 750000 in
/-- The stored power table represents powers in the extension in (1), and γ has order 1023. -/
theorem parent_power_table :
    let f : F4[X] := X ^ 5 + X ^ 2 + 1
    let z := AdjoinRoot.root f
    let γ := z + z ^ 2 + AdjoinRoot.of f omega4
    orderOf γ = 1023 ∧
    ∃ coordinates : (Fin 5 → F4) ≃ₗ[F4] AdjoinRoot f,
      (∀ a, coordinates a = ∑ i : Fin 5, AdjoinRoot.of f (a i) * z ^ i.val) ∧
      ∀ k : Fin 1023, coordinates gammaPowers[k.val]! = γ ^ k.val := by
  let f : F4[X] := X ^ 5 + X ^ 2 + 1
  let z := AdjoinRoot.root f
  let γ := z + z ^ 2 + AdjoinRoot.of f omega4
  let e : Fin 5 → F4 := ![1, 0, 0, 0, 0]
  let step (t : Array (Fin 5 → F4)) := t.push (gammaStep t.back!)
  let table (n : ℕ) := (List.range' 0 n).foldl (fun (t : Array (Fin 5 → F4)) _ => step t) #[e]
  have hStorage : gammaPowers = table 1022 := by
    change (forIn ([:1022] : Std.Legacy.Range) #[e]
      (fun (_ : ℕ) t => (pure (.yield (step t)) : Id _))).run = _
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    rfl
  have hs (n : ℕ) : table (n + 1) = step (table n) := by
    simp only [table, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hSize (n : ℕ) : (table n).size = n + 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hs, show (step (table n)).size = (table n).size + 1 from Array.size_push _, ih]
  have hRead (n k : ℕ) (hk : k ≤ n) : (table n)[k]! = (gammaStep^[k]) e := by
    induction n generalizing k with
    | zero =>
      have h : k = 0 := by omega
      subst k
      rfl
    | succ n ih =>
      rw [hs]
      change ((table n).push (gammaStep (table n).back!))[k]! = _
      by_cases h : k ≤ n
      · have hlt : k < (table n).size := by rw [hSize]; omega
        rw [getElem!_pos ((table n).push (gammaStep (table n).back!)) k
          (by rw [Array.size_push]; omega), Array.getElem_push_lt hlt,
          ← getElem!_pos (table n) k hlt]
        exact ih k h
      · have heq : k = (table n).size := by rw [hSize]; omega
        rw [heq, getElem!_pos ((table n).push (gammaStep (table n).back!)) (table n).size
          (by rw [Array.size_push]; omega), Array.getElem_push_eq,
          Array.back!, hSize, Nat.add_sub_cancel, ih n le_rfl, Function.iterate_succ_apply']
  obtain ⟨coordinates, hEval, hPower⟩ := parent_field_model
  have hAt (k : Fin 1023) : coordinates gammaPowers[k.val]! = γ ^ k.val := by
    rw [hStorage]
    exact (congrArg coordinates (hRead 1022 k.val (by omega))).trans (hPower k.val)
  have hIter (k : ℕ) (hk : k ≤ 1022) : gammaPowers[k]! = (gammaStep^[k]) e := by
    rw [hStorage]
    exact hRead _ _ hk
  have hStep (a : Fin 5 → F4) (i : Fin 5) :
      gammaStep a i = mulZ a i + mulZ (mulZ a) i + omega4 * a i := by
    fin_cases i <;> rfl
  have hReturn : (gammaStep^[1023]) e = e := by
    rw [show (1023 : ℕ) = 1022 + 1 by rfl, Function.iterate_succ_apply', ← hIter 1022 le_rfl]
    funext i
    exact (hStep _ i).trans (parent_power_cycle.2.2.2 i)
  have hPeriod : γ ^ 1023 = 1 := by
    calc
      _ = coordinates ((gammaStep^[1023]) e) := (hPower _).symm
      _ = coordinates e := congrArg coordinates hReturn
      _ = 1 := by simpa only [Function.iterate_zero_apply, pow_zero] using hPower 0
  refine ⟨?_, coordinates, hEval, hAt⟩
  apply le_antisymm (orderOf_le_of_pow_eq_one (by decide) hPeriod)
  by_contra! hlt
  let k : Fin 1023 := ⟨orderOf γ, hlt⟩
  let codes := gammaPowers.toList.map extensionCoordinateNumber
  have hLen : codes.length = 1023 := parent_power_cycle.1
  have hEntry (i : Fin 1023) : codes[i.val]'(by rw [hLen]; exact i.isLt) =
      extensionCoordinateNumber gammaPowers[i.val]! := by
    have hi : i.val < gammaPowers.size := by rw [hStorage, hSize]; exact i.isLt
    rw [getElem!_pos gammaPowers i.val hi]
    simp only [codes, List.getElem_map, Array.getElem_toList]
  have hx : coordinates gammaPowers[k.val]! = coordinates gammaPowers[(0 : Fin 1023).val]! := by
    rw [hAt k, hAt 0]
    change γ ^ orderOf γ = γ ^ 0
    rw [pow_zero]
    exact pow_orderOf_eq_one γ
  have he : codes[k.val]'(by rw [hLen]; exact k.isLt) =
      codes[(0 : Fin 1023).val]'(by rw [hLen]; decide) := by
    rw [hEntry k, hEntry 0, coordinates.injective hx]
  have hz : orderOf γ = 0 := parent_power_cycle.2.2.1.getElem_inj_iff.mp he
  have hp : 0 < orderOf γ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨1023, by decide, hPeriod⟩)
  omega

end DumerZinovievDistanceFive.StabilizerCodes

/-! ## Prerequisite: the puncture code and dual distance -/

/-! Binary parity checks, cyclic generator and defining zeros, BCH bounds and the constraint rank (Sections 2.2 and 2.3). -/

namespace DumerZinovievDistanceFive.StabilizerCodes.Model

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option maxRecDepth 1800

def generator : ℕ := 0xfa646e2f3cf476265f

/-- Divide binary polynomials in the coefficient convention of equation (5). -/
def maskRemainder (m : ℕ) : ℕ :=
  (List.range 270).foldl (fun u i =>
    let k := 269 - i
    if u.testBit (71 + k) then u ^^^ (generator <<< k) else u) m

section CyclicPuncture

/-- The real and imaginary components of every Hermitian Gram equation. -/
def binaryCheckEntry (r : Fin 200) (j : Fin 341) : ZMod 2 :=
  let i : Fin 10 := Fin.ofNat 10 (r.val / 20)
  let l : Fin 10 := Fin.ofNat 10 (r.val / 2)
  let x := parentH i j * conjugate (parentH l j)
  if r.val % 2 = 0 then x.re else x.im

def binaryCheckTable : Array (Array (ZMod 2)) :=
  Array.ofFn fun r : Fin 200 => Array.ofFn fun j : Fin 341 => binaryCheckEntry r j

def binaryChecks : Matrix (Fin 200) (Fin 341) (ZMod 2) := fun r j =>
  let row := binaryCheckTable[r.val]'(by simp [binaryCheckTable])
  row[j.val]'(by simp [row, binaryCheckTable, Array.getElem_ofFn])

def binaryPunctureCode : Submodule (ZMod 2) (Fin 341 → ZMod 2) :=
  LinearMap.ker binaryChecks.mulVecLin

def basisRowIndices : Array (Fin 200) := #[
  0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
  13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 27,
  28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
  44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
  57, 58, 59, 66, 68, 69, 78, 88, 110, 112, 113, 114,
  115, 116, 117, 118, 119, 132, 134, 135, 136, 138, 154]

def truncatedInverseRows : Array ℕ := #[
  0x41e58cb0349538c0c6, 0x1771b119fb1afee3d0, 0x5f4627fcbecae53cf8, 0x7a342b568de64efb79,
  0x7525fad9598d854ae6, 0x28cd4e6a1c739857e2, 0x35d6f5dc4749f8395a, 0x4da1d16ae457df34a5,
  0x5cbc92ee17b4281468, 0x50f754b0bfa5d374f7, 0x1fc7ee67f67574553d, 0x1214b0ce1810a55b5b,
  0x24638576c803618905, 0x5c214b7d05b4912ff6, 0x2b880bf5eaed7a3bd9, 0x1d20b9f486cfb1e6b,
  0x6366c4407cee74a27d, 0x27c6456e0523ce033d, 0x1aebc1fea0161eafd4, 0x21144eb3081e2b7769,
  0x31e46f36734eee569d, 0x6889ffd0cfdc08f5dd, 0x6badaa39e086025193, 0x63258365543235f15d,
  0x3f17d754205bdcd965, 0x64bac9761aca2cfd1c, 0x38c0abeecd7a9fa7f5, 0xc68d026c486624e5d,
  0x4c4d3bbe6e6c97de74, 0x2eba4ae6dff53fe633, 0x72cbebaf7286203394, 0x70527db8a6ad4ada7d,
  0x45087d0ee2f62fc058, 0x76d75a5dd46b6b9640, 0x27dee007f28b2439a8, 0x1d1a7820af5f42cac3,
  0x5f579cbeb0be056d79, 0x3ed09b4f225a65aa99, 0x71f47c629b2bb1e534, 0x6ccaf74ad0de6faf7f,
  0x5028f7b3c0a2cf2ee9, 0x5b492ee8544beaf0a1, 0x5d9d83eda9e4589d91, 0x709fb0ebc3fc6bbaf0,
  0x5683d96de510a38d37, 0x4b3b3646fa80960f50, 0x5953c62e3030386de1, 0x53a1c5a82c2dc8da72,
  0x5be6957e8d56abbac5, 0x617b23d2b35a8e3726, 0x49321f66d6824cacbc, 0x274ab60d3e1478e816,
  0x25702adf0d4ab33100, 0x7a35fdf05f07f04eec, 0x5205748b834ab3cf56, 0x46e598fec621a7930a,
  0x1efd8915a1f760c79a, 0x266cd2ff7e73da3494, 0x65d052a5d748edece2, 0x644cdc183eb5fb5c18,
  0x2fc7c9260d56eaae4e, 0x2d4b2efe1972c44d8f, 0x2fdca89398861adadf, 0x78be5d8e6f0bd40ab3,
  0x305acbbbf556e7d381, 0x46baca6606fa19a456, 0x72f42aa79fcf8c2703, 0x7f7e64791439b34cd,
  0x784e6ee0f90c224665, 0x2150b617376db6a279, 0x49fdc1d4b0643fa304]

def rowCombinationData : Array ℕ := #[
  0x1, 0x0, 0x2, 0x4,
  0x8, 0x10, 0x20, 0x40,
  0x80, 0x100, 0x200, 0x400,
  0x800, 0x1000, 0x2000, 0x4000,
  0x8000, 0x10000, 0x20000, 0x40000,
  0x6, 0x4, 0x80000, 0x0,
  0x100000, 0x200000, 0x400000, 0x800000,
  0x1000000, 0x2000000, 0x4000000, 0x8000000,
  0x10000000, 0x20000000, 0x40000000, 0x80000000,
  0x100000000, 0x200000000, 0x400000000, 0x800000000,
  0x18, 0x10, 0x300000, 0x200000,
  0x1000000000, 0x0, 0x2000000000, 0x4000000000,
  0x8000000000, 0x10000000000, 0x20000000000, 0x40000000000,
  0x80000000000, 0x100000000000, 0x200000000000, 0x400000000000,
  0x800000000000, 0x1000000000000, 0x2000000000000, 0x4000000000000,
  0x60, 0x40, 0xc00000, 0x800000,
  0x6000000000, 0x4000000000, 0x8000000000000, 0x0,
  0x10000000000000, 0x20000000000000, 0x3a815142488adb, 0x25000280811514,
  0x203b5033a2b53, 0x4054a02245404, 0x128a15473023b5, 0x25140a8a204540,
  0xa29d5169088bc, 0x4510a28211150, 0x40000000000000, 0x14048a0244450,
  0x180, 0x100, 0x3000000, 0x2000000,
  0x18000000000, 0x10000000000, 0x30000000000000, 0x20000000000000,
  0x80000000000000, 0x0, 0xea892401e02912, 0x45000a2a41454,
  0xc8000515320b93, 0x140428a005154, 0x80a865409aa87c, 0x1504a80255050,
  0xfa033156d082a7, 0x25440a08854114, 0x28bb4173a8353, 0x515482a250404,
  0x600, 0x400, 0xc000000, 0x8000000,
  0x60000000000, 0x40000000000, 0x1f8153c2c99fcf, 0x25000280811514,
  0xeed924a3443d46, 0x45000a2a41454, 0x100000000000000, 0x0,
  0x200000000000000, 0x400000000000000, 0x800000000000000, 0x1000000000000000,
  0x2000000000000000, 0x4000000000000000, 0x8000000000000000, 0x10000000000000000,
  0x1800, 0x1000, 0x30000000, 0x20000000,
  0x180000000000, 0x100000000000, 0x606ff011e7f57, 0x4054a02245404,
  0xc940479f325ac7, 0x140428a005154, 0x600000000000000, 0x400000000000000,
  0x20000000000000000, 0x0, 0x40000000000000000, 0x80000000000000000,
  0x100000000000000000, 0x15021140282a54410, 0x200000000000000000, 0x90400450a88a11400,
  0x6000, 0x4000, 0xc0000000, 0x80000000,
  0x600000000000, 0x400000000000, 0x379e1fcd1066f5, 0x25140a8a204540,
  0x81f82fc0bff82c, 0x1504a80255050, 0x1800000000000000, 0x1000000000000000,
  0xc0000000000000000, 0x80000000000000000, 0x400000000000000000, 0x0,
  0x1cc53448315bc26264, 0x85001044020210050, 0x73c22dc4046d79486e, 0x95020510080a44044,
  0x18000, 0x10000, 0x300000000, 0x200000000,
  0x1800000000000, 0x1000000000000, 0xe78df3eb199ec, 0x4510a28211150,
  0xdf473b5e55c3b3, 0x25440a08854114, 0x6000000000000000, 0x4000000000000000,
  0x115021140282a54410, 0x15021140282a54410, 0x1495354c717be36234, 0x85001044020210050,
  0x3e2afd19a8571c1a35, 0x0, 0x64b137bde5b8af0ba2, 0x44251440a8a50144,
  0x60000, 0x40000, 0xc00000000, 0x800000000,
  0x6000000000000, 0x4000000000000, 0x414048a0244450, 0x14048a0244450,
  0x79efc3d1f8757, 0x515482a250404, 0x18000000000000000, 0x10000000000000000,
  0x290400450a88a11400, 0x90400450a88a11400, 0x7a920d9504eddd082a, 0x95020510080a44044,
  0x64f512a9a5100a0ae6, 0x44251440a8a50144, 0x13b995de53c9ffa608, 0x0]

def selectedRows : Matrix (Fin 71) (Fin 341) (ZMod 2) :=
  fun i j => binaryChecks basisRowIndices[i.val]! j

def restrictedChecks : Matrix (Fin 71) (Fin 71) (ZMod 2) :=
  fun i j => selectedRows i (Fin.castLE (by decide) j)

def truncatedInverse : Matrix (Fin 71) (Fin 71) (ZMod 2) :=
  fun i j => if (truncatedInverseRows[i.val]!).testBit j.val then 1 else 0

def checkRowCombinations : Matrix (Fin 200) (Fin 71) (ZMod 2) :=
  fun i j => if (rowCombinationData[i.val]!).testBit j.val then 1 else 0

def selectRowsMatrix : Matrix (Fin 71) (Fin 200) (ZMod 2) :=
  fun i j => if basisRowIndices[i.val]! = j then 1 else 0

def selectColumnsMatrix : Matrix (Fin 341) (Fin 71) (ZMod 2) :=
  fun i j => if i.val = j.val then 1 else 0

set_option maxHeartbeats 1000000 in
/-- The 200 binary Gram equations have rank 71, hence their kernel has
dimension 270. The identities for the rank certificate use the parent in (1). -/
theorem binary_puncture_dimension :
    binaryChecks.rank = 71 ∧ Module.finrank (ZMod 2) binaryPunctureCode = 270 := by
  have hRows : ∀ i j, (selectRowsMatrix * binaryChecks) i j = selectedRows i j := by
    intro i j
    simp only [Matrix.mul_apply, selectRowsMatrix, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, selectedRows]
  have hColumns : ∀ i j, (selectedRows * selectColumnsMatrix) i j = restrictedChecks i j := by
    intro i j
    change (∑ k : Fin 341, selectedRows i k * (if k.val = j.val then 1 else 0)) = _
    rw [Finset.sum_eq_single (Fin.castLE (by decide) j)]
    · simp only [Fin.val_castLE, if_true, mul_one, restrictedChecks]
    · intro k _ hk
      have hne : k.val ≠ j.val := fun he => hk (Fin.ext he)
      rw [if_neg hne, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  have hInv : ∀ i j, (restrictedChecks * truncatedInverse) i j =
      (1 : Matrix (Fin 71) (Fin 71) (ZMod 2)) i j := by
    native_decide
  have hFactor : ∀ i j, (checkRowCombinations * selectedRows) i j = binaryChecks i j := by
    native_decide
  have hUpper : binaryChecks.rank ≤ 71 := by
    rw [← Matrix.ext hFactor]
    exact (Matrix.rank_mul_le_left checkRowCombinations selectedRows).trans
      (Matrix.rank_le_width checkRowCombinations)
  have hLower : 71 ≤ binaryChecks.rank := by
    have h1 := Matrix.rank_mul_le_left restrictedChecks truncatedInverse
    rw [Matrix.ext hInv, Matrix.rank_one, Fintype.card_fin] at h1
    have h2 := Matrix.rank_mul_le_left selectedRows selectColumnsMatrix
    rw [Matrix.ext hColumns] at h2
    have h3 := Matrix.rank_mul_le_right selectRowsMatrix binaryChecks
    rw [Matrix.ext hRows] at h3
    exact h1.trans (h2.trans h3)
  have hRank := Nat.le_antisymm hUpper hLower
  refine ⟨hRank, ?_⟩
  have hNull := LinearMap.finrank_range_add_finrank_ker binaryChecks.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hNull
  change binaryChecks.rank + Module.finrank (ZMod 2) binaryPunctureCode = 341 at hNull
  omega

/-- The binary dual has dimension 71 and has exactly 2⁷¹ words. -/
theorem puncture_dual_parameters :
    Module.finrank (ZMod 2) binaryPunctureCode.dualAnnihilator = 71 ∧
    Nat.card binaryPunctureCode.dualAnnihilator = 2 ^ 71 := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq binaryPunctureCode
  rw [binary_puncture_dimension.2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hDim : Module.finrank (ZMod 2) binaryPunctureCode.dualAnnihilator = 71 := by omega
  refine ⟨hDim, ?_⟩
  let e := dotProductEquiv (ZMod 2) (Fin 341)
  letI : Finite (Module.Dual (ZMod 2) (Fin 341 → ZMod 2)) :=
    Finite.of_injective e.symm e.symm.injective
  letI := Fintype.ofFinite binaryPunctureCode.dualAnnihilator
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hDim]

def binaryCheckIndex (i l : Fin 10) (b : Fin 2) : Fin 200 :=
  Fin.ofNat 200 (20 * i.val + 2 * l.val + b.val)

def binarySupport (u : Fin 341 → ZMod 2) : Finset (Fin 341) :=
  univ.filter fun j => u j ≠ 0

/-- A binary word satisfies the Gram equations exactly when its support is admissible. -/
theorem binary_mem_iff_admissible (u : Fin 341 → ZMod 2) :
    u ∈ binaryPunctureCode ↔ IsAdmissible (binarySupport u) := by
  let T := binarySupport u
  have hu (j : Fin 341) : j ∈ T ↔ u j ≠ 0 := by simp [T, binarySupport]
  have hOne : ∀ q : ZMod 2, q ≠ 0 → q = 1 := by decide
  have hRow (r : Fin 200) : (binaryChecks.mulVecLin u) r = ∑ j ∈ T, binaryChecks r j := by
    change (∑ j, binaryChecks r j * u j) = _
    rw [← Finset.sum_subset (subset_univ T) (f := fun j => binaryChecks r j * u j)]
    · exact Finset.sum_congr rfl (fun j hj => by rw [hOne _ ((hu j).mp hj), mul_one])
    · intro j _ hj
      rw [show u j = 0 from not_not.mp (fun hz => hj ((hu j).mpr hz)), mul_zero]
  let real : F4 →ₗ[ZMod 2] ZMod 2 := QuadraticAlgebra.reₗ 1 1
  let imag : F4 →ₗ[ZMod 2] ZMod 2 := QuadraticAlgebra.imₗ 1 1
  have hIndex : ∀ (i l : Fin 10) (b : Fin 2),
      Fin.ofNat 10 ((binaryCheckIndex i l b).val / 20) = i ∧
      Fin.ofNat 10 ((binaryCheckIndex i l b).val / 2) = l ∧ (binaryCheckIndex i l b).val % 2 = b.val := by
    native_decide
  change binaryChecks.mulVecLin u = 0 ↔ _
  constructor
  · intro h i l
    apply QuadraticAlgebra.ext
    · have hz := congrFun h (binaryCheckIndex i l 0)
      rw [hRow] at hz
      change real (∑ j ∈ T, parentH i j * conjugate (parentH l j)) = 0
      rw [map_sum]
      simpa only [binaryChecks, binaryCheckTable, Array.getElem_ofFn, binaryCheckEntry, (hIndex i l 0).1, (hIndex i l 0).2.1,
        (hIndex i l 0).2.2, Fin.val_zero, if_true, real, QuadraticAlgebra.reₗ_apply] using hz
    · have hz := congrFun h (binaryCheckIndex i l 1)
      rw [hRow] at hz
      change imag (∑ j ∈ T, parentH i j * conjugate (parentH l j)) = 0
      rw [map_sum]
      simpa only [binaryChecks, binaryCheckTable, Array.getElem_ofFn, binaryCheckEntry, (hIndex i l 1).1, (hIndex i l 1).2.1,
        (hIndex i l 1).2.2, Fin.val_one, one_ne_zero, if_false, imag,
        QuadraticAlgebra.imₗ_apply] using hz
  · intro h
    funext r
    rw [hRow]
    change (∑ j ∈ T, binaryChecks r j) = 0
    let i := Fin.ofNat 10 (r.val / 20)
    let l := Fin.ofNat 10 (r.val / 2)
    have hG := h i l
    by_cases hb : r.val % 2 = 0
    · have hz := congrArg real hG
      rw [map_sum, map_zero] at hz
      simpa only [binaryChecks, binaryCheckTable, Array.getElem_ofFn, binaryCheckEntry, hb, if_true, i, l, real, QuadraticAlgebra.reₗ_apply] using hz
    · have hz := congrArg imag hG
      rw [map_sum, map_zero] at hz
      simpa only [binaryChecks, binaryCheckTable, Array.getElem_ofFn, binaryCheckEntry, hb, if_false, i, l, imag, QuadraticAlgebra.imₗ_apply] using hz

def exponentSet : Finset ℕ := {1, 4, 16, 64, 256, 511, 895, 991, 1015, 1021}

def definingZeros : Finset ℕ :=
  (exponentSet ×ˢ exponentSet).image (fun p => ((p.1 + 2 * p.2) % 1023) / 3)

def evalGenerator (s : ℕ) (i : Fin 5) : F4 :=
  ∑ k ∈ (Finset.range 72).filter (fun k => generator.testBit k),
    gammaPowers[(3 * s * k) % 1023]! i

/-- The defining-set and generator computations in Proposition 2.1. The
consecutive zero ranges are the inputs to the two BCH bounds. -/
theorem cyclic_puncture_certificate :
    (∀ a ∈ exponentSet, a % 3 = 1) ∧
    definingZeros.card = 71 ∧ 341 - definingZeros.card = 270 ∧
    generator.testBit 71 = true ∧ generator < 2 ^ 72 ∧
    (∀ s : Fin 341, s.val ∈ definingZeros → (2 * s.val) % 341 ∈ definingZeros) ∧
    (∀ s : Fin 341, s.val ∈ definingZeros → (341 - s.val) % 341 ∈ definingZeros) ∧
    (∀ s : Fin 341, (∀ i : Fin 5, evalGenerator s.val i = 0) ↔ s.val ∈ definingZeros) ∧
    (∀ s : Fin 13, (335 + s.val) % 341 ∈ definingZeros) ∧
    (∀ s : Fin 31, 214 + s.val ∉ definingZeros) ∧
    (∀ k : Fin 270, IsAdmissible (retained (generator <<< k.val))) := by
  native_decide

def generatorWord (k : Fin 270) (j : Fin 341) : ZMod 2 :=
  if (generator <<< k.val).testBit j.val then 1 else 0

/-- The shifted copies of the polynomial in (5) form a basis of the binary
puncture code. No wraparound is needed for these 270 basis vectors. -/
theorem puncture_generator_span :
    binaryPunctureCode =
      Submodule.span (ZMod 2) (Set.range generatorWord) := by
  classical
  have hPivot : ∀ k l : Fin 270, l ≤ k →
      generatorWord l (Fin.ofNat 341 (71 + k.val)) = if l = k then 1 else 0 := by
    native_decide
  have hLI : LinearIndependent (ZMod 2) generatorWord := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    let s := univ.filter fun j : Fin 270 => g j ≠ 0
    have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let k := s.max' hs
    have hk : g k ≠ 0 := (mem_filter.mp (Finset.max'_mem s hs)).2
    let j := Fin.ofNat 341 (71 + k.val)
    have hz : (∑ l : Fin 270, g l * generatorWord l j) = 0 := by
      have he := congrFun hg j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
    rw [Finset.sum_eq_single k] at hz
    · rw [hPivot k k le_rfl, if_pos rfl, mul_one] at hz
      exact hk hz
    · intro l _ hlk
      by_cases hle : l ≤ k
      · rw [hPivot k l hle, if_neg hlk, mul_zero]
      · have hl : g l = 0 := by
          by_contra hn
          exact hle (s.le_max' l (mem_filter.mpr ⟨mem_univ _, hn⟩))
        rw [hl, zero_mul]
    · simp only [mem_univ, not_true_eq_false, false_implies]
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply (binary_mem_iff_admissible _).mpr
    have he : binarySupport (generatorWord k) = retained (generator <<< k.val) := by
      ext j
      simp [binarySupport, generatorWord, retained]
    rw [he]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRows⟩ := cyclic_puncture_certificate
    exact hRows k
  · rw [binary_puncture_dimension.2, finrank_span_eq_card hLI, Fintype.card_fin]

/-- The puncture space is invariant under one cyclic shift. -/
theorem puncture_is_cyclic (u : Fin 341 → ZMod 2) (hu : u ∈ binaryPunctureCode) :
    (fun j => u (j + 340)) ∈ binaryPunctureCode := by
  let shift : (Fin 341 → ZMod 2) →ₗ[ZMod 2] (Fin 341 → ZMod 2) :=
    { toFun := fun x j => x (j + 340)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hRows : ∀ k : Fin 270, IsAdmissible (binarySupport (fun j =>
      generatorWord k (j + 340))) := by
    native_decide
  have hInvariant : binaryPunctureCode ≤ binaryPunctureCode.comap shift := by
    calc
      binaryPunctureCode = Submodule.span (ZMod 2) (Set.range generatorWord) :=
        puncture_generator_span
      _ ≤ binaryPunctureCode.comap shift := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        change shift (generatorWord k) ∈ binaryPunctureCode
        apply (binary_mem_iff_admissible _).mpr
        exact hRows k
  have hMem : u ∈ binaryPunctureCode.comap shift := hInvariant hu
  exact Submodule.mem_comap.mp hMem

/-- The all-ones word belongs to the Euclidean dual, as in Proposition 2.1. -/
theorem all_ones_in_puncture_dual (u : Fin 341 → ZMod 2) (hu : u ∈ binaryPunctureCode) :
    (∑ j, u j * (1 : ZMod 2)) = 0 := by
  let coordinateSum : (Fin 341 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ j, x j
      map_add' := by intro x y; exact Finset.sum_add_distrib
      map_smul' := by
        intro c x
        change (∑ j, c * x j) = c * ∑ j, x j
        exact (Finset.mul_sum ..).symm }
  have hRows : ∀ k : Fin 270, (∑ j, generatorWord k j) = 0 := by
    native_decide
  have hIncluded : binaryPunctureCode ≤ LinearMap.ker coordinateSum := by
    rw [puncture_generator_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change coordinateSum (generatorWord k) = 0
    exact hRows k
  have hMem : u ∈ LinearMap.ker coordinateSum := hIncluded hu
  have h := LinearMap.mem_ker.mp hMem
  simpa only [mul_one] using h

def witnessCoordinate (i : Fin 5) : Fin 341 := ![0, 62, 93, 124, 186] i

def witnessProjection : binaryPunctureCode →ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
  { toFun := fun u i => u.val (witnessCoordinate i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def witnessFiberMask (bits : Fin 5 → ZMod 2) : ℕ :=
  (List.finRange 5).foldl (fun m i =>
    let j := (witnessCoordinate i).val
    if (if m.testBit j then 1 else 0 : ZMod 2) = bits i then m
    else m ^^^ (generator <<< j)) 0

def witnessFiberWord (bits : Fin 5 → ZMod 2) (j : Fin 341) : ZMod 2 :=
  if (witnessFiberMask bits).testBit j.val then 1 else 0

/-- The projection onto J is surjective, and its zero fiber has dimension 265. -/
theorem witness_fiber_dimension :
    Function.Surjective witnessProjection ∧
      Module.finrank (ZMod 2) (LinearMap.ker witnessProjection) = 265 := by
  have hMasks : ∀ bits : Fin 5 → ZMod 2,
      IsAdmissible (binarySupport (witnessFiberWord bits)) ∧
      ∀ i, witnessFiberWord bits (witnessCoordinate i) = bits i := by
    native_decide
  have hOnto : Function.Surjective witnessProjection := by
    intro bits
    have hm := hMasks bits
    exact ⟨⟨witnessFiberWord bits, (binary_mem_iff_admissible _).mpr hm.1⟩, funext hm.2⟩
  refine ⟨hOnto, ?_⟩
  have hDim := LinearMap.finrank_range_add_finrank_ker witnessProjection
  rw [LinearMap.range_eq_top.mpr hOnto, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, binary_puncture_dimension.2] at hDim
  omega

/-- Adjoining the five coordinates in J to the Gram constraints raises the rank from 71 to 76. -/
theorem augmented_constraint_rank :
    let coordinateRows : Matrix (Fin 5) (Fin 341) (ZMod 2) :=
      fun i j => if j = witnessCoordinate i then 1 else 0
    let augmented := Matrix.fromRows binaryChecks coordinateRows
    binaryChecks.rank = 71 ∧ augmented.rank = 76 := by
  let coordinateRows : Matrix (Fin 5) (Fin 341) (ZMod 2) :=
    fun i j => if j = witnessCoordinate i then 1 else 0
  let augmented := Matrix.fromRows binaryChecks coordinateRows
  let K := augmented.mulVecLin.ker
  let W := LinearMap.ker witnessProjection
  have hGram (u : Fin 341 → ZMod 2) (i : Fin 200) :
      augmented.mulVecLin u (Sum.inl i) = binaryChecks.mulVecLin u i := by
    simp only [augmented, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl]
  have hCoordinate (u : Fin 341 → ZMod 2) (i : Fin 5) :
      augmented.mulVecLin u (Sum.inr i) = u (witnessCoordinate i) := by
    change (∑ j, (if j = witnessCoordinate i then 1 else 0) * u j) = _
    simp [ite_mul]
  have hMap : W.map binaryPunctureCode.subtype = K := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext r
      cases r with
      | inl i =>
        change augmented.mulVecLin v.val (Sum.inl i) = 0
        rw [hGram]
        have hz : binaryChecks.mulVecLin v.val = 0 := LinearMap.mem_ker.mp v.property
        exact congrFun hz i
      | inr i =>
        change augmented.mulVecLin v.val (Sum.inr i) = 0
        rw [hCoordinate]
        have hz : witnessProjection v = 0 := LinearMap.mem_ker.mp hv
        exact congrFun hz i
    · intro hu
      have hz : augmented.mulVecLin u = 0 := LinearMap.mem_ker.mp hu
      have hp : u ∈ binaryPunctureCode := by
        apply LinearMap.mem_ker.mpr
        funext i
        rw [← hGram]
        exact congrFun hz (Sum.inl i)
      have hw : (⟨u, hp⟩ : binaryPunctureCode) ∈ W := by
        apply LinearMap.mem_ker.mpr
        funext i
        exact (hCoordinate u i).symm.trans (congrFun hz (Sum.inr i))
      exact ⟨⟨u, hp⟩, hw, rfl⟩
  have hDim : Module.finrank (ZMod 2) K = 265 := by
    rw [← hMap, Submodule.finrank_map_subtype_eq]
    exact witness_fiber_dimension.2
  have hNull := LinearMap.finrank_range_add_finrank_ker augmented.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hNull
  change augmented.rank + Module.finrank (ZMod 2) K = 341 at hNull
  change binaryChecks.rank = 71 ∧ augmented.rank = 76
  exact ⟨binary_puncture_dimension.1, by omega⟩

end CyclicPuncture

def binaryEuclideanDual {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Submodule (ZMod 2) (ι → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  P.dualAnnihilator.comap (dotProductEquiv (ZMod 2) ι).toLinearMap

section PunctureBCH

open Polynomial

abbrev PunctureRootField := AlgebraicClosure (ZMod 2)

private noncomputable def punctureRootPolynomial : (ZMod 2)[X] :=
  X ^ 10 + X ^ 9 + X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1

private def punctureRootStep (a : Fin 10 → ZMod 2) : Fin 10 → ZMod 2 :=
  let coordinates := #[a 9, a 0, a 1 + a 9, a 2 + a 9, a 3 + a 9, a 4, a 5, a 6,
    a 7 + a 9, a 8 + a 9]
  fun i => coordinates[i.val]!

private def punctureRootBitStep (a : BitVec 10) : BitVec 10 :=
  (a <<< 1) ^^^ (if a.getLsbD 9 then 0x31d else 0)

private def punctureRootBits : ℕ → BitVec 10
  | 0 => 1
  | n + 1 => punctureRootBitStep (punctureRootBits n)

private def rootCoordinates (a : BitVec 10) (i : Fin 10) : ZMod 2 :=
  if a.getLsbD i.val then 1 else 0

private def punctureRootPower (n : ℕ) : Fin 10 → ZMod 2 :=
  rootCoordinates (punctureRootBits n)

private def punctureRootPowers : Array (Fin 10 → ZMod 2) :=
  ((List.iterate punctureRootBitStep 1 1024).map rootCoordinates).toArray

private noncomputable def rootCoordinateEval (a : PunctureRootField) :
    (Fin 10 → ZMod 2) →ₗ[ZMod 2] PunctureRootField where
  toFun v :=
    let C := algebraMap (ZMod 2) PunctureRootField
    C (v 0) + C (v 1) * a + C (v 2) * a ^ 2 + C (v 3) * a ^ 3 + C (v 4) * a ^ 4 +
      C (v 5) * a ^ 5 + C (v 6) * a ^ 6 + C (v 7) * a ^ 7 + C (v 8) * a ^ 8 + C (v 9) * a ^ 9
  map_add' x y := by
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' c x := by
    simp only [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_mul]
    ring

private def rootMaskCoordinates (m s : ℕ) : Fin 10 → ZMod 2 :=
  ∑ j ∈ (Finset.range 341).filter (fun j => m.testBit j), punctureRootPowers[(3 * s * j) % 1023]!

/-- The coordinate calculations of evaluations at the 341st roots of unity
agree with evaluations in a field. -/
private theorem puncture_root_model :
    ∃ z : PunctureRootField, orderOf z = 341 ∧
      ∀ m s : ℕ, rootMaskCoordinates m s = 0 →
        (∑ j ∈ (Finset.range 341).filter (fun j => m.testBit j), z ^ (s * j)) = 0 := by
  have hDegree : punctureRootPolynomial.natDegree = 10 := by
    unfold punctureRootPolynomial
    compute_degree <;> norm_num
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero PunctureRootField
    punctureRootPolynomial (degree_ne_of_natDegree_ne (by rw [hDegree]; decide))
  have hRoot : a ^ 10 + a ^ 9 + a ^ 8 + a ^ 4 + a ^ 3 + a ^ 2 + 1 = 0 := by
    simpa only [punctureRootPolynomial, map_add, map_pow, aeval_X, map_one] using ha
  have hTwo : (2 : PunctureRootField) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) PunctureRootField) (show (2 : ZMod 2) = 0 by decide)
  have hDuplicate (x : PunctureRootField) : x + x = 0 := by
    linear_combination x * hTwo
  have hRelation : a ^ 10 = 1 + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 8 + a ^ 9 := by
    linear_combination hRoot - hTwo * (1 + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 8 + a ^ 9)
  have hStep (v : Fin 10 → ZMod 2) :
      rootCoordinateEval a (punctureRootStep v) = rootCoordinateEval a v * a := by
    change
      (algebraMap (ZMod 2) PunctureRootField) (v 9) +
      (algebraMap (ZMod 2) PunctureRootField) (v 0) * a +
      (algebraMap (ZMod 2) PunctureRootField) (v 1 + v 9) * a ^ 2 +
      (algebraMap (ZMod 2) PunctureRootField) (v 2 + v 9) * a ^ 3 +
      (algebraMap (ZMod 2) PunctureRootField) (v 3 + v 9) * a ^ 4 +
      (algebraMap (ZMod 2) PunctureRootField) (v 4) * a ^ 5 +
      (algebraMap (ZMod 2) PunctureRootField) (v 5) * a ^ 6 +
      (algebraMap (ZMod 2) PunctureRootField) (v 6) * a ^ 7 +
      (algebraMap (ZMod 2) PunctureRootField) (v 7 + v 9) * a ^ 8 +
      (algebraMap (ZMod 2) PunctureRootField) (v 8 + v 9) * a ^ 9 = _
    simp only [map_add]
    change _ =
      ((algebraMap (ZMod 2) PunctureRootField) (v 0) +
      (algebraMap (ZMod 2) PunctureRootField) (v 1) * a +
      (algebraMap (ZMod 2) PunctureRootField) (v 2) * a ^ 2 +
      (algebraMap (ZMod 2) PunctureRootField) (v 3) * a ^ 3 +
      (algebraMap (ZMod 2) PunctureRootField) (v 4) * a ^ 4 +
      (algebraMap (ZMod 2) PunctureRootField) (v 5) * a ^ 5 +
      (algebraMap (ZMod 2) PunctureRootField) (v 6) * a ^ 6 +
      (algebraMap (ZMod 2) PunctureRootField) (v 7) * a ^ 7 +
      (algebraMap (ZMod 2) PunctureRootField) (v 8) * a ^ 8 +
      (algebraMap (ZMod 2) PunctureRootField) (v 9) * a ^ 9) * a
    linear_combination -((algebraMap (ZMod 2) PunctureRootField) (v 9)) * hRelation
  have hCoordStep : ∀ v : Fin 1024,
      rootCoordinates (punctureRootBitStep (BitVec.ofFin v)) =
        punctureRootStep (rootCoordinates (BitVec.ofFin v)) := by
    native_decide
  have hPower (n : ℕ) : rootCoordinateEval a (punctureRootPower n) = a ^ n := by
    induction n with
    | zero =>
      change (algebraMap (ZMod 2) PunctureRootField) 1 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 2 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 3 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 4 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 5 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 6 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 7 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 8 +
        (algebraMap (ZMod 2) PunctureRootField) 0 * a ^ 9 = a ^ 0
      simp
    | succ n ih =>
      have hh := hCoordStep (punctureRootBits n).toFin
      change rootCoordinates (punctureRootBitStep (punctureRootBits n)) =
        punctureRootStep (rootCoordinates (punctureRootBits n)) at hh
      change rootCoordinateEval a (rootCoordinates (punctureRootBitStep (punctureRootBits n))) =
        a ^ (n + 1)
      rw [hh, hStep]
      exact (congrArg (· * a) ih).trans (pow_succ a n).symm
  have hIterate (n : ℕ) : (punctureRootBitStep^[n]) 1 = punctureRootBits n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, punctureRootBits]
  have hTable (i : ℕ) (hi : i < punctureRootPowers.size) :
      punctureRootPowers[i]'hi = punctureRootPower i := by
    change ((List.iterate punctureRootBitStep 1 1024).map rootCoordinates)[i]'(by
      simpa only [punctureRootPowers, List.size_toArray] using hi) = _
    simp only [List.getElem_map, List.getElem_iterate, hIterate, punctureRootPower]
  have hCycleCert : punctureRootPower 1023 = punctureRootPower 0 ∧
      punctureRootPower 396 + punctureRootPower 363 = punctureRootPower 0 ∧
      punctureRootPower 459 + punctureRootPower 366 = punctureRootPower 0 := by
    native_decide
  have hPeriod : a ^ 1023 = 1 := by
    simpa only [hPower, pow_zero] using congrArg (rootCoordinateEval a) hCycleCert.1
  have hAt33 : a ^ 33 ≠ 1 := by
    have h := congrArg (rootCoordinateEval a) hCycleCert.2.1
    rw [map_add, hPower, hPower, hPower, pow_zero] at h
    intro h33
    rw [show a ^ 396 = a ^ 33 * a ^ 363 by rw [← pow_add], h33, one_mul, hDuplicate] at h
    exact zero_ne_one h
  have hAt93 : a ^ 93 ≠ 1 := by
    have h := congrArg (rootCoordinateEval a) hCycleCert.2.2
    rw [map_add, hPower, hPower, hPower, pow_zero] at h
    intro h93
    rw [show a ^ 459 = a ^ 93 * a ^ 366 by rw [← pow_add], h93, one_mul, hDuplicate] at h
    exact zero_ne_one h
  refine ⟨a ^ 3, ?_, ?_⟩
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rwa [← pow_mul]
    · intro p hp hd
      have hpBound := Nat.le_of_dvd (by decide : 0 < 341) hd
      have hFactors : ∀ x : Fin 342, x.val.Prime → x.val ∣ 341 →
          x.val = 11 ∨ x.val = 31 := by native_decide
      rcases hFactors ⟨p, by omega⟩ hp hd with h | h
      · have h' : p = 11 := h
        subst p
        rw [← pow_mul]
        exact hAt93
      · have h' : p = 31 := h
        subst p
        rw [← pow_mul]
        exact hAt33
  · intro m s h
    have he := congrArg (rootCoordinateEval a) h
    rw [rootMaskCoordinates, map_sum, map_zero] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro j _
    let n := 3 * s * j
    have hlt : n % 1023 < punctureRootPowers.size := by
      rw [punctureRootPowers, List.size_toArray, List.length_map, List.length_iterate]
      have := Nat.mod_lt n (by decide : 0 < 1023)
      omega
    change (a ^ 3) ^ (s * j) = rootCoordinateEval a punctureRootPowers[n % 1023]!
    rw [getElem!_pos punctureRootPowers (n % 1023) hlt, hTable _ hlt, hPower, ← pow_mul]
    have hn : a ^ n = a ^ (n % 1023) := by
      nth_rw 1 [← Nat.mod_add_div n 1023]
      rw [pow_add, pow_mul, hPeriod, one_pow, mul_one]
    simpa only [n, Nat.mul_assoc] using hn
private def punctureDualGenerator : ℕ :=
  0x626194272694f1f55a3dc4128399571766b374754ce0a411de2d57c794b27214c323

private def punctureDualGeneratorWord (k : Fin 71) (j : Fin 341) : ZMod 2 :=
  if (punctureDualGenerator <<< k.val).testBit j.val then 1 else 0

set_option maxHeartbeats 900000 in
/-- The shifted reciprocal check polynomial spans the binary Euclidean dual. -/
theorem puncture_dual_generator_span :
    binaryEuclideanDual binaryPunctureCode =
      Submodule.span (ZMod 2) (Set.range punctureDualGeneratorWord) := by
  classical
  have hPivot : ∀ k l : Fin 71, l ≤ k →
      punctureDualGeneratorWord l (Fin.ofNat 341 (270 + k.val)) =
        if l = k then 1 else 0 := by native_decide
  have hOrth : ∀ (k : Fin 71) (l : Fin 270),
      (∑ j, punctureDualGeneratorWord k j * generatorWord l j) = 0 := by
    native_decide
  have hLI : LinearIndependent (ZMod 2) punctureDualGeneratorWord := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    by_contra hi
    let S := univ.filter fun j : Fin 71 => a j ≠ 0
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let k := S.max' hS
    have hk : a k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    let j := Fin.ofNat 341 (270 + k.val)
    have hsum : (∑ l : Fin 71, a l * punctureDualGeneratorWord l j) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun ha j
    rw [Finset.sum_eq_single k] at hsum
    · rw [hPivot k k le_rfl, if_pos rfl, mul_one] at hsum
      exact hk hsum
    · intro l _ hlk
      by_cases hle : l ≤ k
      · rw [hPivot k l hle, if_neg hlk, mul_zero]
      · have hl : a l = 0 := by
          by_contra hn
          exact hle (S.le_max' l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
        rw [hl, zero_mul]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  have hDim : Module.finrank (ZMod 2) (binaryEuclideanDual binaryPunctureCode) = 71 := by
    exact (((dotProductEquiv (ZMod 2) (Fin 341)).ofSubmodule'
      binaryPunctureCode.dualAnnihilator).finrank_eq).trans puncture_dual_parameters.1
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    let f := dotProductEquiv (ZMod 2) (Fin 341) (punctureDualGeneratorWord k)
    change f ∈ binaryPunctureCode.dualAnnihilator
    apply (Submodule.mem_dualAnnihilator f).mpr
    have hle : binaryPunctureCode ≤ LinearMap.ker f := by
      rw [puncture_generator_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      change (∑ j, punctureDualGeneratorWord k j * generatorWord l j) = 0
      exact hOrth k l
    exact fun x hx => LinearMap.mem_ker.mp (hle hx)
  · rw [hDim, finrank_span_eq_card hLI, Fintype.card_fin]

set_option maxHeartbeats 1300000 in
set_option exponentiation.threshold 300 in
/-- The two BCH bounds of Proposition 2.1, for the puncture code and its
binary Euclidean dual. -/
theorem puncture_bch_distances :
    (∀ u ∈ binaryPunctureCode, u ≠ 0 → 14 ≤ weight u) ∧
    (∀ u ∈ binaryEuclideanDual binaryPunctureCode, u ≠ 0 → 32 ≤ weight u) := by
  classical
  obtain ⟨z, hOrder, hRoot⟩ := puncture_root_model
  let K := PunctureRootField
  let C := algebraMap (ZMod 2) K
  let value := fun (s : ℕ) => (z ^ s : K)
  let evaluate := fun (s : ℕ) => (show (Fin 341 → ZMod 2) →ₗ[ZMod 2] K from
    { toFun := fun u => ∑ j, C (u j) * (z ^ (s * j.val) : K)
      map_add' := by intro x y; simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def,
          mul_assoc, Finset.mul_sum, C] })
  have hShift (m k s : ℕ) (hk : k ≤ 341) (hm : m < 2 ^ (341 - k))
      (hZero : rootMaskCoordinates m s = 0) :
      evaluate s (fun j => if (m <<< k).testBit j.val then 1 else 0) = 0 := by
    let f := fun j : ℕ => if m.testBit j then (value s) ^ j else 0
    have hBase : (∑ j ∈ Finset.range 341, f j) = 0 := by
      have h := hRoot m s hZero
      rw [Finset.sum_filter] at h
      simpa only [f, value, ← pow_mul] using h
    have hSmall : (∑ j ∈ Finset.range (341 - k), f j) = 0 := by
      rw [Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)), hBase]
      intro j _ hj
      have hj' : 341 - k ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
      have hb : m.testBit j = false :=
        Nat.testBit_eq_false_of_lt (hm.trans_le (Nat.pow_le_pow_right (by decide) hj'))
      simp [f, hb]
    change (∑ j : Fin 341, C (if (m <<< k).testBit j.val then 1 else 0) * z ^ (s * j.val)) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => C (if (m <<< k).testBit j then 1 else 0) * z ^ (s * j)) 341]
    have hSplit : k + (341 - k) = 341 := by omega
    nth_rw 1 [← hSplit]
    rw [Finset.sum_range_add]
    have hFirst : (∑ j ∈ Finset.range k,
        C (if (m <<< k).testBit j then 1 else 0) * z ^ (s * j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [Nat.testBit_shiftLeft, show ¬k ≤ j from Nat.not_le.mpr (Finset.mem_range.mp hj), C]
    rw [hFirst, zero_add]
    calc
      _ = ∑ j ∈ Finset.range (341 - k), value s ^ k * f j := by
        apply Finset.sum_congr rfl
        intro j _
        have hj : k ≤ k + j := Nat.le_add_right _ _
        rw [Nat.testBit_shiftLeft, decide_eq_true hj, Bool.true_and, Nat.add_sub_cancel_left]
        by_cases hb : m.testBit j <;> simp [hb, f, value, C, ← pow_mul, Nat.mul_add, pow_add]
      _ = 0 := by rw [← Finset.mul_sum, hSmall, mul_zero]
  have hPrimalZeros : ∀ s : Fin 13, rootMaskCoordinates generator (335 + s.val) = 0 := by
    native_decide
  have hDualZeros : ∀ s : Fin 31, rootMaskCoordinates punctureDualGenerator (214 + s.val) = 0 := by
    native_decide
  have hz : z ≠ 0 := by
    have h := pow_orderOf_eq_one z
    rw [hOrder] at h
    rintro rfl
    norm_num at h
  have hPoints : Function.Injective (fun j : Fin 341 => z ^ j.val) := by
    intro i j he
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := z) _ _ he
    · simp [hOrder, i.isLt]
    · simp [hOrder, j.isLt]
  have hVandermonde (u : Fin 341 → ZMod 2) (hu : u ≠ 0) (b δ : ℕ)
      (hZeros : ∀ t : Fin (δ - 1), evaluate (b + t.val) u = 0) : δ ≤ weight u := by
    by_contra! hsmall
    let S := binarySupport u
    change S.card < δ at hsmall
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let w := S.card
    let e : S ≃ Fin w := S.equivFin
    let c := fun j : Fin w => (e.symm j).val
    have hc (j : Fin w) : u (c j) ≠ 0 := (Finset.mem_filter.mp (e.symm j).property).2
    have hcInj : Function.Injective c :=
      fun _ _ h => e.symm.injective (Subtype.ext h)
    let points := fun j : Fin w => z ^ (c j).val
    let M : Matrix (Fin w) (Fin w) K :=
      fun i j => z ^ ((b + i.val) * (c j).val)
    have hV : M = (Matrix.vandermonde points).transpose *
          Matrix.diagonal (fun j => z ^ (b * (c j).val)) := by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
      change (z ^ ((b + i.val) * (c j).val) : K) = (z ^ (c j).val) ^ i.val * z ^ (b * (c j).val)
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have hDet : IsUnit M.det := by
      rw [hV, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
      apply IsUnit.mul
      · rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
        exact hPoints.comp hcInj
      · exact (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hz)).isUnit
    let x : Fin w → K := fun j => C (u (c j))
    have hSys : M.mulVec x = 0 := by
      funext i
      have hi : i.val < δ - 1 := by have := i.isLt; dsimp [w] at this; omega
      have hZero := hZeros ⟨i.val, hi⟩
      change (∑ j, C (u j) * z ^ ((b + i.val) * j.val)) = 0 at hZero
      change (∑ j, z ^ ((b + i.val) * (c j).val) * C (u (c j))) = 0
      have hReindex : (∑ j : Fin w, C (u (c j)) * z ^ ((b + i.val) * (c j).val)) =
          ∑ j ∈ S, C (u j) * z ^ ((b + i.val) * j.val) := by
        exact Finset.sum_bij (fun j _ => c j) (fun j _ => (e.symm j).property)
          (fun _ _ _ _ h => hcInj h)
          (fun j hj => ⟨e ⟨j, hj⟩, Finset.mem_univ _, by simp [c]⟩) (fun _ _ => rfl)
      calc
        _ = ∑ j ∈ S, C (u j) * z ^ ((b + i.val) * j.val) :=
          (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans hReindex
        _ = ∑ j : Fin 341, C (u j) * z ^ ((b + i.val) * j.val) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hzu : u j = 0 := not_not.mp fun hn =>
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          simp [C, hzu]
        _ = 0 := hZero
    have hx : x = 0 := by
      calc
        x = M⁻¹.mulVec (M.mulVec x) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet]
          exact (Matrix.one_mulVec x).symm
        _ = 0 := by rw [hSys, Matrix.mulVec_zero]
    let j : Fin w := ⟨0, Finset.card_pos.mpr hS⟩
    exact hc j ((map_eq_zero_iff C (algebraMap (ZMod 2) K).injective).mp (congrFun hx j))
  constructor
  · intro u hu hne
    apply hVandermonde u hne 335 14
    intro t
    have hIncluded : binaryPunctureCode ≤ LinearMap.ker (evaluate (335 + t.val)) := by
      rw [puncture_generator_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      have hk : k.val ≤ 341 := by omega
      have hm : generator < 2 ^ (341 - k.val) :=
        (by decide : generator < 2 ^ 72) |>.trans_le
          (Nat.pow_le_pow_right (by decide) (by have := k.isLt; omega))
      exact hShift generator k.val _ hk hm (hPrimalZeros t)
    exact LinearMap.mem_ker.mp (hIncluded hu)
  · intro u hu hne
    apply hVandermonde u hne 214 32
    intro t
    have hIncluded : binaryEuclideanDual binaryPunctureCode ≤
        LinearMap.ker (evaluate (214 + t.val)) := by
      rw [puncture_dual_generator_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      have hk : k.val ≤ 341 := by omega
      have hm : punctureDualGenerator < 2 ^ (341 - k.val) :=
        (by native_decide : punctureDualGenerator < 2 ^ 271) |>.trans_le
          (Nat.pow_le_pow_right (by decide) (by have := k.isLt; omega))
      exact hShift punctureDualGenerator k.val _ hk hm (hDualZeros t)
    exact LinearMap.mem_ker.mp (hIncluded hu)

/-- The dual weights other than 0 and 341 lie in the range used in (8). -/
theorem puncture_dual_weight_range (y : Fin 341 → ZMod 2)
    (hy : y ∈ binaryEuclideanDual binaryPunctureCode) (hzero : y ≠ 0) (hone : y ≠ 1) :
    32 ≤ weight y ∧ weight y ≤ 309 := by
  have hOne : (1 : Fin 341 → ZMod 2) ∈ binaryEuclideanDual binaryPunctureCode := by
    let f := dotProductEquiv (ZMod 2) (Fin 341) (1 : Fin 341 → ZMod 2)
    change f ∈ binaryPunctureCode.dualAnnihilator
    apply (Submodule.mem_dualAnnihilator f).mpr
    intro u hu
    change (∑ j, 1 * u j) = 0
    simpa only [one_mul, mul_one] using all_ones_in_puncture_dual u hu
  have hne : y + 1 ≠ 0 := by
    intro h
    apply hone
    funext j
    have hj : y j + 1 = 0 := congrFun h j
    exact (by decide : ∀ a : ZMod 2, a + 1 = 0 → a = 1) (y j) hj
  have hComplement : weight (y + 1) + weight y = 341 := by
    have hFlip : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ a = 0 := by decide
    have hCard : (univ.filter fun j : Fin 341 => y j = 0).card +
        (univ.filter fun j : Fin 341 => y j ≠ 0).card = (univ : Finset (Fin 341)).card :=
      Finset.card_filter_add_card_filter_not (s := univ) (fun j : Fin 341 => y j = 0)
    simpa only [weight, Pi.add_apply, Pi.one_apply, hFlip, Finset.card_univ, Fintype.card_fin]
      using hCard
  have hLower := puncture_bch_distances.2 y hy hzero
  have hOther := puncture_bch_distances.2 (y + 1)
    ((binaryEuclideanDual binaryPunctureCode).add_mem hy hOne) hne
  exact ⟨hLower, by omega⟩

end PunctureBCH

end DumerZinovievDistanceFive.StabilizerCodes.Model

namespace DumerZinovievDistanceFive.StabilizerCodes

open DumerZinovievDistanceFive.StabilizerCodes.Model Polynomial
open Finset hiding restrict
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500

set_option maxHeartbeats 750000 in
/-- The generator Gram conditions are equivalent to Hermitian
self-orthogonality after coordinate projection. -/
theorem parent_projection_self_orthogonal (T : Finset (Fin 341)) :
    IsAdmissible T ↔
      ∀ x ∈ parentCode, ∀ y ∈ parentCode,
        hermitian conjugate (restrict T x) (restrict T y) = 0 := by
  constructor
  · intro hGram
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hPair :
        hermitian conjugate (restrict T (parentEncode a)) (restrict T (parentEncode b)) =
        ∑ l, ∑ i, (a i * conjugate (b l)) *
          (∑ j : T, parentH i j * conjugate (parentH l j)) := by
      change (∑ j : T, (∑ i, a i * parentH i j) *
        conjugate (∑ l, b l * parentH l j)) = _
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (univ : Finset T))]
      congr 1
      funext i
      rw [Finset.sum_comm (s := (univ : Finset T))]
      congr 1
      funext l
      congr 1
      funext j
      ring
    rw [hPair]
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro i _
    have hg := hGram i l
    rw [← Finset.sum_attach T] at hg
    rw [Finset.univ_eq_attach, hg, mul_zero]
  · intro hOrth i l
    let row (r : Fin 10) : Fin 10 → F4 := fun j => if j = r then 1 else 0
    have hRow (r : Fin 10) (j : Fin 341) : parentEncode (row r) j = parentH r j := by
      change (∑ v, (if v = r then 1 else 0) * parentH v j) = _
      simp [ite_mul]
    have h := hOrth (parentEncode (row i)) ⟨row i, rfl⟩ (parentEncode (row l)) ⟨row l, rfl⟩
    change (∑ j : T, parentEncode (row i) j * conjugate (parentEncode (row l) j)) = 0 at h
    simp only [hRow] at h
    rw [← Finset.sum_attach T, ← Finset.univ_eq_attach]
    exact h

end DumerZinovievDistanceFive.StabilizerCodes

/-! ## Prerequisite: the explicit construction -/

/-! All Table 8 masks, the common logical witness, and the worked example (Proposition 3.2 and Appendix A). -/

namespace DumerZinovievDistanceFive.StabilizerCodes.Model

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option maxRecDepth 1800

/-- The 99 masks in Table 8, in increasing order of weight. -/
def appendixMasks : Array ℕ := #[
  0x1f732cfa63f800c42aefffd6fefdc2cd5b9ecbad4a91004f9f42c810000a082108000241c0000000010001,
  0x848152560112d420100000804094011c00000040900000100024af7d2787deb7ea5fdfdeef97fdf7f57ff,
  0x1fffff5fffe7d8000d0282c3b1c41059fce6015daa3bdf3094c8c1701300003102c20a4008042201082101,
  0x111e3630e27ff86efffdf1bf9dec7de5f803e27ec638dce12390870020008610600404808000001000007,
  0x18263fffffffffffffffd460484606a14807b0062575d1c968f02092903004601800404404000008c02121,
  0x19efdf1eb7fffffffffffffef7fe7ff13382082f00030e0120820070120800210400024000080000000001,
  0x13fffffaffff4663fffbe7fffff6ffffc00446763100078008000410100630200e00024100080000080021,
  0x2a2c220000000004000102cccf2ffff7ebc23cf5ffdfffff7fffffffffffff,
  0x1fdf75f67fefffff97cff2df77ffeffef800005c002007c00000619000080879040c4641c1100800082021,
  0x3202502000143800000040000051611cddbffaf7afaf9ffffffffffffffffffffff,
  0x1fefdfffffc7fffffff7ffcb0cc789304c9fff7f6f3f4a3900000052000400280200004000100008010005,
  0x1f1947f99fffbdffc49c2ee3fd9fbffeb6bfffffffa7dde9c0020010100028300000004001000000010001,
  0x1fffffae4637fffffffffff0218a3ff0dfe2cb77eafe7df100424832024c48200020004800000000000001,
  0x10180082b82000000000000000000000000000040001c579fffffffdfbffffbffffffffffff9fdd7bcfd3d,
  0x1fffffffffffe159a66cd00ffffbdffffffc77fc7dfffb7100000850022000390000004000000000000001,
  0x3ffff7fbff1da87fffffffffeff7ecbbfffe06501010c200180407a100c416901400248000c008808c005,
  0x1ffffeffeb67f7ffdbddff1fcfff3ff7f7f9fe6e00a10a0900400812100e00210642024100290041002023,
  0x8005204441048802010010a04106101811104001125afafd3d3bb69777f3eff7ffffdffeffffffbffff,
  0x1fd95bd7d867bfffef9ffff9fffffffffffefefdd7e0cc4008400072004c40790402424000000000000001,
  0x1cee3cecb997fffffebffffffffffffffffdffff73c30a0910000812804200200002404008200841010105,
  0x1b7800fe41fca27a8011ff0001064070208d01fd0827ffbdc54243b8c8d05be9cbf6c1d6dbe7f9ffbfa17f,
  0x1fe7ffdf457ffffffffffff9fffeff3fffffdfffda22040930020853820a00210000066101000000000003,
  0x13fd3e9da16fffffd2ffffdafffef6b7ef13b7f5eac00e011801d872104a40f80e400650010f087809012d,
  0x1bfefeffeef8dffeb9c7fd773bfeb1f7fbfffefff729cc0b21824532004048790242024100290981090001,
  0x1de5fdfff05fffffffffffdafffefe77bff7ffbff6260a4124400811d24c00390c00044800b00000310121,
  0x1c57ff90fffffffffffffffffffeffbffffffffffdf5020831b0707811c000210000004000100000000003,
  0x19ffffffde97f77ffffffffbb7bfffffff96f7ff7f5e618800004810126c40310610444000010809091003,
  0x1fffffffffff8dbb7ffdaaffffffff7dfbfcffffffd800400180001b400a006905402a720038089000001b,
  0x321ecdffefffffffffffffffffffffefffffffeb6fb4140080c0012120846212dc00c4108320048012001,
  0x1cf7fd3fffbabfffe733af6f72fadffb3fffffff0cc234690bf0d0198079532fe802017200944006224a05,
  0x1cafff9cb24eee7ffffe78ff5ebffffebffffffffffed80108400810000a09e94c436c414818087e29013d,
  0x86c00008c00008b000000000105a9866e4dfcf04ffffffffffffffffe7fffffff7f7fffffffffff,
  0x129f7a46ed1fffffffffffffffffffffcfbf7ffff6fe1a71204200709049c86c01c44a4101016848092123,
  0x1ffffffffffffffdbffb5fffff7f7afffffffffffdf0e64ac80c0070000480213c081c40c0140000c12021,
  0x1ffffffff7ddfffffffffffffffffffffffbfec6c9a7ba0fc8000050104c002d2e000c6800310030082ac1,
  0x1ffffffffffffbfff76f0efffffffff7dffd7fff7fa421f208404850000a4969098007c9d2600e1e080021,
  0x400000000131300000001406508e65655f6fffffff6fffbfde7bffffef5ff58fffbffdf7ff7ffcf77ff3,
  0x1affffffff1fffffffffff3e375eef85ffcdaf7ec79fffffdfc240784247402904420c490b680046010327,
  0xbffdfdfbffffffffffffffffffffffffffffefffffd838ff84e60100dc64020060006c100190000020201,
  0x8100002065913229cf70d4c0001000175926602b69ffb7fdfffffffffeffeffffffffffffffbdffffff,
  0xb3eed6ff0fddf5979fb7daaf284e1be8dfafdbce97afe70ff9fe39afd11b6afee0e7d718ae1137346fc91,
  0x15b4ffeaff713355db677fbd6f756e1ad6efcc5df433b9e374bdfff6beb4e7b19f5dd9621e3cce983b32c9,
  0x1b7e276717346fff7fee791dffd6b6d4f9cb37dddfb7cfabe61dda7be7d929efc33b6247964e2a47b2599f,
  0x15e747beefbf8977cdcef6f6c5240fdd5bfe76f7bd4ebff2f6effef5fdbc96bdaad0bbd50e57e0c5609b4b,
  0xb7f7f7adbff62fcf78b39d9ffff7168cbdff0de7bb4bb5ef6669d3787dd76ed7d7a90f04122c1bff42ff7,
  0x1bf1fc4af4d4c0ff9f9bdedbbdeaf4ff93fd3fff3edf31debd96baf5effb7bf2cf26cbe4a5c30226bbcf1b,
  0xe7feffa96ec9b2cf7dbfc71ff23f943ffefb5afb777bf7af7dff6fd98a954f2de7f35517dd083a754c7c3,
  0x1df4addbdb7f3fbe7e9f4657f3e9f137ef7fe7bf7f3ee31f33fab6f1e693f3e7b7ff16781fac302585f5b7,
  0xee59eb7acd5ffd35f9fbfe83bdf7bef3fdf77fdfb6e6db5e4be47597ffdf36fecf2dfd2609801b9cdf857,
  0x1bbefbbafd6e9bff47f932ddbed42dc5fedd5ebffbf1ed7f3f7ff6579fe78fb7affa6a52b1f90b875a8779,
  0x1ffea95bfacb497fc7cf7bedebff2f7adfec7dedfd49fa71d1ffdbffddf9bee33fff90f78f064c2b4933ed,
  0x17bffebd737cdbff6dfdb60de7ef46693effddef3f7cffddbffedb3ebed9bae3fb5ec962fff8a41225176d,
  0x1fdefbf7df327fe7d8defddbeae7f74dfcd99bffb2ebaff6f3f9f6bff6ef87bf4ff653499c1cf977a68f03,
  0x1de6f7fdfbdff1fdfedf7df6f4febd7f337e62ee2dcf8fd7ffbd5dfb7fdbbfb7d6d92ecfe387ae045e3149,
  0x1fff77fbcfcf7d7f663fbdf7b777effe7fbf9d7e5daf3e7eeff7beb5e59b9ebd37ec7ed266cf24db1a1247,
  0x1f5be5fefeeb6269b8ffb7ececcbbfefdacef5affff7ffff7f6f5eff7f6f67f5fefbfed0447da33218e857,
  0x1517ffeefefffffffe9fad5c9ff6fd3fb77ef3ed7f4bf6dfde369fffe6f7677bf7f74afe62a287d1487337,
  0x1ffeffdfdfbecb1bdefae5fbdddfffe3fc6fbbf72fd67fff9ee7dd9fedf5fefbaff86c7eba2d199f986219,
  0x1b2efbfb7fffedef7bd1fbd9feec75fff9ffbffcdef677cb1cbb7fdefffdfdebfff7937453037ed44adb91,
  0x1ef9bfcfd2737ed6ffffbdfb7fbddfffdecdfdeff7eb7efebffde7d3ddff5df57fb7a5650fc54f503d1d27,
  0x1fffffffffdfbfffffffffceffffffffefffffff059b91d0c30a8959e0fffffffffc166e47470c2e2766c5,
  0x1f377ffdfce6e6ffdf77ffcdf737ffdfff66efdffff3f7fefa79ffdef7bbfee7e37f42d68bb86b9d622b55,
  0x17fee7eefbfe6efdff7f9c7f7783edf77fff7ff7be7fdffd4bdf1f7ff7ffdefffdfe50d8c71667f0335dc7,
  0x1fe5ff7ffff8c625f77dfcbfff78ffefbfbfdf7dfeff7f9feffbfdfffffffbbdbde3fe6a7f9a782a349003,
  0x18ff7ff3bf737f7be7dffffffeffefbf7dfff69ebd5fef7ef7ddbffbe2fffffbffda876182defbb147642d,
  0xffbbfff7bbffefdfdbfffdbb3fffdfeffeb67cffffff7d7affff5fef5f657fffb4e2adc1fc11f3d46d325,
  0x1ff7fd7fbf9fceffefeed7efbf6bff3fffabff3ffdbfbcdfde8fffffff7fffff3bfede758b0c0fad910e2f,
  0x1fffdf9fafeffdff3fdfff7ffebfd5fffffff6d7fdfbfdff7efa7fdeb5fff7ebfabe42eb5b9c13af42d857,
  0x1fbfbaf97fefaff8fdfefffff67efffffbffef7fffff7f9ddf7ff3ffffeeeffef67f356a7990e5b40eb03f,
  0xbffcfff3dbf3fffdfffffff6fffffffffbbfe67edfedbfdedbbfffe73fff7fdfffe5ac1dc7b5e083a466f,
  0xffffffbbfef3fdfdbfe7f7fffdf7fbafdffffefffdbfdfcffc7ff3fffffff6fbfdf344be9a7da47663a21,
  0x17fffefd7fefffdefeff5ffff7e5dffffdfff6effdbfeffefff6befffffdffffcfbebc6376e51660132edb,
  0x1ff7fffefdeffbeff7fff777cfffe7effffbfafffffdffbdfefffe7fbffffebff7ef0e65c5ae226d36d965,
  0x17e7bfffff7efbfffdffffdfefefd3fffbf7fff7fbfbfffefffffeffbcbfbffffffbb4df3a10cd35700d3b,
  0xffffffffff7ebd77fdffffedf7fffdf7fdffd7ffebffe7ffffffff7ffbffff7ff76df652424942de31f2f,
  0x1bfffeffffeffffbfffffffbfbfd7667ffbdfffffffffdfedfffffffbfbbffbfbffe376783ef4605835759,
  0x1f7fdefafffe7fafffffff7fbffffbfffefbfff77defff7fdbffffffffffffffffffc0e8a6cc0a7fe43967,
  0x1f7ffffffe7fffffffffdffffeffffffdbff7ffffebf7f7efbfdfffbfdffef7fffff7e4faf503e8d330381,
  0x1f6ffffd3ffffffffffffdffffffffefffffff7efffffdffffbdffdf7ffebeffffff62fc821aa36372d19f,
  0x1fffdfdfffffffffffffffdf7fffff7fbafffffeffbf7bfffdfffbffffffffbffffe884d38f8c76e3b6137,
  0xfffffffffdefedffffff7ffffbffffffff7ffffde9ffffdffffffffffffffffffffa94b97c06a1e6d68ad,
  0x1fffffedebff8ffeffffffffffffefefffffffffffff7fffffffffffffffffffffff517daa7f68c4165163,
  0x1ffffffffffffff7fffefd7fffff7ffffffffefffffdffbf7fffffffffffffffffff1a5361e12ef961f385,
  0x1fefbfdfffffffefffffeffffbffffffffffffffffffffffdffffffffffffffefffe8ce37b1decb4c8e847,
  0x1ffffffffffffddffffffbfffffffdfffefffffeffffdffffffffffffffffffffbfe62cfb14e9ac7aaebd1,
  0x1ffffffeffefeffffdfdfffffffeffffffffffff9fffffffffffffffbffffffb7fffdfcbe57526f8ac1edd,
  0x1effefffdfff7ffdffffffffffdfffffffffffffffeffefffffffffffffffffffbffcef5269583dcff5dd3,
  0x1feffffffffffffffffffffbffdf7ffffffffbfffffdfffffffffffffffffbfffffef4cf6e1b39ed71e6f5,
  0x1fffff7bfeffffffffffffffffffffeffffffffffffffffffffffffffffffffefffe55efb7e66a7f64e327,
  0x1fffffffbffffffffffffffffffffefffffffffffffffffffffffffffdffffffffff5373a4cdbbede678cf,
  0x1ffffffffffffffffffffffffbdfffffffffdfffffffffffffffffffffffffffffffdacd2f9d7dbcbccf17,
  0x1ffffffffffffffffffffff7ffffefffffffdffffffffffffffffffffffffffffffee75c7d7bf7d3637d57,
  0x1ffffffffffdffffffffffffffffffffffffffffdffffffffffffffffffdffffffff7ef31ff6cfa3bf765b,
  0x1fffffffffff3ff77f7ffffffdfffffffeffffffefb3fffffdf97efff7fffffef7ffffffffffffbebfdfff,
  0x1ffffffffffff7ffffff7ffffffffffffffffffffffffffffffefffffffffffffffe9dfff7d7ef7df03f5f,
  0x1fffffffffffffffffffffffffffdfffffffffffeffffffffffffffffffffffffffff7fbbcd7f1fd67bbfd,
  0x1ffffffffffffffffff7dfffbffffd7fefdfffffbffbf7fffffffffffbfbfeffffffdfffdffffff7fdffff,
  0x1ffffffeefffffffffffefdffffffdffff7fffffaffffbffffbffdffffefffffffffffff7ffffd7fffffff,
  0x1fffffffffdfbfffffffffceffffffffeffffffffffffffffffeff7fbffffffffffffffffffbffffffffb9
]

def appendixMask (k : Fin 99) : ℕ := appendixMasks[k.val]!

theorem appendix_mask_certificates :
    ∀ k : Fin 99,
      let m := appendixMask k
      let T := retained m
      m < 2 ^ 341 ∧ T.card = 132 + 2 * k.val ∧ maskRemainder m = 0 ∧
      IsAdmissible T ∧ ∀ j ∈ commonCoordinates, j ∈ T := by
  native_decide

end DumerZinovievDistanceFive.StabilizerCodes.Model

namespace DumerZinovievDistanceFive.StabilizerCodes

open DumerZinovievDistanceFive.StabilizerCodes.Model Polynomial
open Finset hiding restrict
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500

set_option maxHeartbeats 750000 in
/-- Proposition 3.2, using the same witness from equation (6) at every length. -/
theorem explicit_family (k : Fin 99) :
    let n := 132 + 2 * k.val
    let m := appendixMask k
    let T := retained m
    let u : Fin 341 → ZMod 2 := fun j => if m.testBit j.val then 1 else 0
    let D := parentCode.map (restrict T)
    let v := restrict T commonWitness
    m < 2 ^ 341 ∧ maskRemainder m = 0 ∧ u ∈ binaryPunctureCode ∧
    (∀ j ∈ commonCoordinates, u j = 1) ∧ weight u = n ∧
    T.card = n ∧ Module.finrank F4 D = 10 ∧
    (∀ x ∈ D, IsDualWord conjugate D x) ∧
    (∀ y, IsDualWord conjugate D y → y ≠ 0 → 5 ≤ weight y) ∧
    IsDualWord conjugate D v ∧ weight v = 5 ∧ v ∉ D := by
  let n := 132 + 2 * k.val
  let m := appendixMask k
  let T := retained m
  let u : Fin 341 → ZMod 2 := fun j => if m.testBit j.val then 1 else 0
  obtain ⟨hFits, hSize, hRemainder, hGram, hCommon⟩ := appendix_mask_certificates k
  change T.card = n at hSize
  have hSupport : binarySupport u = T := by
    ext j
    cases hb : m.testBit j.val <;> simp [binarySupport, u, T, retained, hb]
  have hWordWeight : weight u = n := by
    change (binarySupport u).card = n
    rw [hSupport, hSize]
  have hMembership : u ∈ binaryPunctureCode :=
    (binary_mem_iff_admissible u).mpr (hSupport.symm ▸ hGram)
  have hOnes (j : Fin 341) (hj : j ∈ commonCoordinates) : u j = 1 := by
    have hb : m.testBit j.val = true := (Finset.mem_filter.mp (hCommon j hj)).2
    simp [u, hb]
  have hWitness : weight commonWitness = 5 ∧
      (∀ j, commonWitness j ≠ 0 ↔ j ∈ commonCoordinates) ∧
      (∀ i : Fin 10, (∑ j, parentH i j * conjugate (commonWitness j)) = 0) := by
    native_decide
  have hv : IsDualWord conjugate parentCode commonWitness := by
    rintro _ ⟨a, rfl⟩
    change (∑ j, (∑ i, a i * parentH i j) * conjugate (commonWitness j)) = 0
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum, hWitness.2.2 i, mul_zero]
  obtain ⟨hDim, _, hSelf, hLower, hLogical, hWeight, hOutside⟩ :=
    puncturing_preserves_distance conjugate parentCode T 240 5 (by decide)
      (by simp only [Fintype.card_fin, hSize]; dsimp [n]; omega)
      (by rw [parent_rank_and_distance.1, hSize]; dsimp [n]; omega)
      parent_rank_and_distance.2.1 parent_dual_distance
      ((parent_projection_self_orthogonal T).mp hGram) commonWitness hv hWitness.1
      (fun j hj => hCommon j ((hWitness.2.1 j).mp hj))
  exact ⟨hFits, hRemainder, hMembership, hOnes, hWordWeight, hSize,
    hDim.trans parent_rank_and_distance.1, hSelf, hLower, hLogical, hWeight, hOutside⟩

end DumerZinovievDistanceFive.StabilizerCodes

/-! ## Prerequisite: the analytic weight interval -/

/-! Affine weight enumerators, the MacWilliams estimate and the analytic interval (Proposition 3.3). -/

namespace DumerZinovievDistanceFive.StabilizerCodes.Model

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option maxRecDepth 1800

section AnalyticInterval

/-- Krawtchouk coefficients evaluated using recurrence (9).
The two entries of the recurrence state are the previous and current terms. -/
def krawtchoukValues (i : ℕ) : Array ℤ := Id.run do
  let mut values : Array ℤ := #[1, 341 - 2 * (i : ℤ)]
  for w in [1:341] do
    let a := (341 - 2 * (i : ℤ)) * values[w]!
    let b := (342 - (w : ℤ)) * values[w - 1]!
    values := values.push ((a - b) / (w + 1 : ℤ))
  return values

def krawtchoukTable : Array (Array ℤ) :=
  (List.range 341).toArray.map krawtchoukValues

/-- The integer divisions used to evaluate (9) are exact. -/
theorem krawtchouk_recurrence_certificate :
    ∀ i : Fin 341,
      let values := krawtchoukTable[i.val]!
      values[0]! = 1 ∧ values[1]! = 341 - 2 * (i.val : ℤ) ∧
      ∀ j : Fin 340,
        let w := j.val + 1
        (w + 1 : ℤ) * values[w + 1]! =
          (341 - 2 * (i.val : ℤ)) * values[w]! -
            (342 - (w : ℤ)) * values[w - 1]! := by
  native_decide

def centralMaximum (w : ℕ) : ℕ :=
  (List.range 278).foldl (fun m i => max m ((krawtchoukTable[i + 32]!)[w]!.natAbs)) 0

def exteriorMaximum (w : ℕ) : ℕ :=
  max ((krawtchoukTable[32]!)[w]!.natAbs) ((krawtchoukTable[33]!)[w]!.natAbs)

def lowerEstimate (w : ℕ) : ℤ :=
  2 * (Nat.choose 341 w : ℤ) - ((2 : ℤ) ^ 71 - 2) * (centralMaximum w : ℤ)

/-- The six-decimal upper bounds in Table 1, in increasing order of weight. -/
def tableOne : Array ℕ := #[
  346150, 681819, 386207, 109740, 232101, 63412, 85961, 77569, 21244, 49818,
  21137, 20918, 25620, 7546, 19532, 10441, 9963, 14822, 4866, 14012,
  8737, 8899, 15352, 5630, 18137, 13298, 13984, 28909, 11739, 41655,
  38956, 35403, 99884, 44769, 163930, 223872, 110859, 619510, 452428, 976616]

/-- Exact sign test and numerical bounds from Proposition 3.3 and Appendix B.
All ratios are compared by cross-multiplication. -/
theorem analytic_interval_certificate :
    (∀ k : Fin 171,
      let w := 2 * k.val
      if 132 ≤ w ∧ w ≤ 210 then 0 < lowerEstimate w else lowerEstimate w < 0) ∧
    (∀ k : Fin 40,
      let w := 132 + 2 * k.val
      let numerator := 10 ^ 6 * (2 ^ 71 - 2) * centralMaximum w
      let denominator := 2 * Nat.choose 341 w
      (tableOne[k.val]! - 1) * denominator < numerator ∧
      numerator ≤ tableOne[k.val]! * denominator) ∧
    (∀ k : Fin 66,
      exteriorMaximum 130 * Nat.choose 341 (2 * k.val) ≤
      exteriorMaximum (2 * k.val) * Nat.choose 341 130) ∧
    (∀ k : Fin 65,
      exteriorMaximum 214 * Nat.choose 341 (212 + 2 * k.val) ≤
      exteriorMaximum (212 + 2 * k.val) * Nat.choose 341 214) ∧
    1866232 * (2 * Nat.choose 341 130) ≤ 10 ^ 6 * (2 ^ 71 - 2) * exteriorMaximum 130 ∧
    1279758 * (2 * Nat.choose 341 214) ≤ 10 ^ 6 * (2 ^ 71 - 2) * exteriorMaximum 214 ∧
    2391389 * (2 * Nat.choose 341 212) ≤ 10 ^ 6 * (2 ^ 71 - 2) * centralMaximum 212 ∧
    10 ^ 6 * (2 ^ 71 - 2) * centralMaximum 212 ≤ 2391390 * (2 * Nat.choose 341 212) := by
  native_decide

/-- Equation (8), from the MacWilliams coefficient formula after separating
its contributions at weights 0 and 341. The remaining weights are 32 through 309. -/
theorem analytic_coefficient_estimate {α : Type} (D : Finset α) (i : α → Fin 278)
    (w A : ℕ) (hCard : D.card = 2 ^ 71 - 2)
    (hTransform : (2 : ℤ) ^ 71 * (A : ℤ) = 2 * (Nat.choose 341 w : ℤ) +
      ∑ y ∈ D, (krawtchoukTable[(i y).val + 32]!)[w]!) :
    lowerEstimate w ≤ (2 : ℤ) ^ 71 * (A : ℤ) := by
  let f := fun k : ℕ => ((krawtchoukTable[k + 32]!)[w]!).natAbs
  have hFold (l : List ℕ) (acc : ℕ) :
      acc ≤ l.foldl (fun m k => max m (f k)) acc ∧
      ∀ k ∈ l, f k ≤ l.foldl (fun m k => max m (f k)) acc := by
    induction l generalizing acc with
    | nil => simp
    | cons x rest ih =>
      have h := ih (max acc (f x))
      constructor
      · exact (le_max_left _ _).trans h.1
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (le_max_right _ _).trans h.1
        · exact h.2 k hk
  have hFloor (y : α) :
      -(centralMaximum w : ℤ) ≤ (krawtchoukTable[(i y).val + 32]!)[w]! := by
    have hn : f (i y).val ≤ centralMaximum w :=
      (hFold (List.range 278) 0).2 _ (List.mem_range.mpr (i y).isLt)
    have hz : (f (i y).val : ℤ) ≤ (centralMaximum w : ℤ) := by exact_mod_cast hn
    have ha : -(((krawtchoukTable[(i y).val + 32]!)[w]!).natAbs : ℤ) ≤
        (krawtchoukTable[(i y).val + 32]!)[w]! := by omega
    exact (neg_le_neg hz).trans ha
  have hSum := Finset.sum_le_sum (s := D) (fun y _ => hFloor y)
  rw [Finset.sum_const, nsmul_eq_mul, hCard] at hSum
  have hc : (((2 ^ 71 - 2 : ℕ)) : ℤ) = (2 : ℤ) ^ 71 - 2 := by norm_num
  rw [hc, mul_neg] at hSum
  rw [hTransform, lowerEstimate]
  omega

end AnalyticInterval

section AffineEnumerator

noncomputable def binaryDualFinset {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Submodule (ZMod 2) (ι → ZMod 2)) : Finset (ι → ZMod 2) := by
  classical exact univ.filter (· ∈ binaryEuclideanDual P)

noncomputable def binaryWeightOn {ι : Type} (J : Finset ι) (u : ι → ZMod 2) : ℕ :=
  (J.filter (fun j => u j ≠ 0)).card

noncomputable def affineBinaryFiber {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Submodule (ZMod 2) (ι → ZMod 2)) (J : Finset ι) : Finset (ι → ZMod 2) := by
  classical exact univ.filter fun u => u ∈ P ∧ ∀ j ∈ J, u j = 1

set_option maxHeartbeats 1100000 in
/-- The binary affine weight enumerator, in the denominator-cleared form of (7). -/
theorem binary_affine_weight_transform {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Submodule (ZMod 2) (ι → ZMod 2)) (J : Finset ι) :
    let D := binaryDualFinset P
    let X := (Polynomial.X : Polynomial ℤ)
    (D.card : Polynomial ℤ) * ∑ u ∈ affineBinaryFiber P J, X ^ binaryWeightOn Jᶜ u =
      ∑ y ∈ D, (-1) ^ binaryWeightOn J y *
        (1 + X) ^ (Jᶜ.card - binaryWeightOn Jᶜ y) * (1 - X) ^ binaryWeightOn Jᶜ y := by
  classical
  let X : Polynomial ℤ := Polynomial.X
  let D := binaryDualFinset P
  let sign : ZMod 2 → Polynomial ℤ := fun q => if q = 0 then 1 else -1
  let pair := fun (y u : ι → ZMod 2) => ∑ j, y j * u j
  let keeps := fun u : ι → ZMod 2 => ∀ j ∈ J, u j = 1
  let term := fun u : ι → ZMod 2 => if keeps u then X ^ binaryWeightOn Jᶜ u else 0
  have hMemD (y : ι → ZMod 2) : y ∈ D ↔ y ∈ binaryEuclideanDual P := by
    simp [D, binaryDualFinset]
  have hBool : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hZ : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hNe : (0 : ZMod 2) ≠ 1 := by decide
  have hSign (x y : ZMod 2) : sign (x + y) = sign x * sign y := by
    rcases hBool x with rfl | rfl <;> rcases hBool y with rfl | rfl <;>
      simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]
  have hAdd (y z u : ι → ZMod 2) : pair (y + z) u = pair y u + pair z u := by
    simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hPair (y u : ι → ZMod 2) :
      (dotProductEquiv (ZMod 2) ι y) u = pair y u := rfl
  have hDot (y : ι → ZMod 2) (hy : y ∈ D) (u : ι → ZMod 2) (hu : u ∈ P) :
      pair y u = 0 := by
    have hy' : (dotProductEquiv (ZMod 2) ι y) ∈ P.dualAnnihilator := (hMemD y).mp hy
    exact ((Submodule.mem_dualAnnihilator _).mp hy') u hu
  have hCancel (u : ι → ZMod 2) :
      (∑ y ∈ D, sign (pair y u)) = if u ∈ P then (D.card : Polynomial ℤ) else 0 := by
    by_cases hu : u ∈ P
    · rw [if_pos hu]
      calc
        _ = ∑ y ∈ D, (1 : Polynomial ℤ) := Finset.sum_congr rfl
          (fun y hy => by rw [hDot y hy u hu]; simp [sign])
        _ = _ := by simp
    · rw [if_neg hu]
      have hNonzero : ∃ φ ∈ P.dualAnnihilator, φ u ≠ 0 := by
        by_contra! h
        exact hu ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P u).mp h)
      obtain ⟨φ, hφ, hφu⟩ := hNonzero
      let e := dotProductEquiv (ZMod 2) ι
      let z := e.symm φ
      have hz : z ∈ D := (hMemD z).mpr (by
        change e (e.symm φ) ∈ P.dualAnnihilator
        simpa only [LinearEquiv.apply_symm_apply] using hφ)
      have hzOne : pair z u = 1 := by
        have hEq : pair z u = φ u := by
          rw [← hPair]
          exact congrArg (fun f : Module.Dual (ZMod 2) (ι → ZMod 2) => f u) (e.apply_symm_apply φ)
        exact (hBool _).resolve_left (hEq ▸ hφu)
      have hzAdd (y : ι → ZMod 2) (hy : y ∈ D) : z + y ∈ D :=
        (hMemD (z + y)).mpr ((binaryEuclideanDual P).add_mem
          ((hMemD z).mp hz) ((hMemD y).mp hy))
      have hzz : z + z = 0 := by
        funext j
        change z j + z j = 0
        exact (by decide : ∀ a : ZMod 2, a + a = 0) (z j)
      have hPerm : (∑ y ∈ D, sign (pair (z + y) u)) = ∑ y ∈ D, sign (pair y u) := by
        apply Finset.sum_bij (fun y _ => z + y) hzAdd
        · intro a _ b _ h
          exact add_left_cancel h
        · intro y hy
          exact ⟨z + y, hzAdd y hy, by rw [← add_assoc, hzz, zero_add]⟩
        · intro y _
          rfl
      simp only [hAdd, hSign, hzOne, sign, one_ne_zero, if_false, neg_one_mul,
        Finset.sum_neg_distrib] at hPerm
      have hTwo : (2 : Polynomial ℤ) * (∑ y ∈ D, sign (pair y u)) = 0 := by
        linear_combination -hPerm
      exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)
  have hSignProd (u y : ι → ZMod 2) :
      sign (pair y u) = ∏ j, sign (y j * u j) := by
    unfold pair
    have h (S : Finset ι) :
        sign (∑ j ∈ S, y j * u j) = ∏ j ∈ S, sign (y j * u j) := by
      induction S using Finset.induction_on with
      | empty => simp [sign]
      | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, hSign, ih]
    exact h univ
  let localTerm := fun (y : ι → ZMod 2) (j : ι) (q : ZMod 2) =>
    sign (y j * q) *
      (if j ∈ J then (if q = 1 then 1 else 0) else if q = 0 then 1 else X)
  have hProduct (y u : ι → ZMod 2) :
      sign (pair y u) * term u = ∏ j, localTerm y j (u j) := by
    rw [hSignProd]
    simp only [localTerm, Finset.prod_mul_distrib]
    congr 1
    by_cases hu : keeps u
    · have h : ∀ j, (if j ∈ J then (if u j = 1 then 1 else 0) else if u j = 0 then 1 else X) =
          (if j ∈ Jᶜ.filter (fun j => u j ≠ 0) then X else 1) := by
        intro j
        by_cases hj : j ∈ J
        · simp [hj, hu j hj]
        · by_cases hz : u j = 0 <;> simp [hj, hz]
      simp only [term, if_pos hu, h, Finset.prod_ite_mem, Finset.prod_const, binaryWeightOn, Finset.univ_inter]
    · dsimp only [keeps] at hu
      push_neg at hu
      obtain ⟨j, hj, hne⟩ := hu
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hne])]
      dsimp only [term]
      rw [if_neg (fun hk => hne (hk j hj))]
  have hLocalSum (y : ι → ZMod 2) (j : ι) :
      (∑ q : ZMod 2, localTerm y j q) =
        if j ∈ J then sign (y j) else 1 + X * sign (y j) := by
    rw [hZ, Finset.sum_pair hNe]
    by_cases hj : j ∈ J <;> simp [localTerm, hj, sign, hNe, mul_comm]
  have hRhs (y : ι → ZMod 2) :
      (∑ u : ι → ZMod 2, sign (pair y u) * term u) =
        (-1 : Polynomial ℤ) ^ binaryWeightOn J y *
          (1 + X) ^ (Jᶜ.card - binaryWeightOn Jᶜ y) * (1 - X) ^ binaryWeightOn Jᶜ y := by
    simp only [hProduct]
    rw [← Fintype.prod_sum (fun j (q : ZMod 2) => localTerm y j q)]
    simp only [hLocalSum]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, univ_inter]
    have hJ : (∏ j ∈ J, sign (y j)) = (-1 : Polynomial ℤ) ^ binaryWeightOn J y := by
      have hs : ∀ j, sign (y j) = if y j ≠ 0 then (-1 : Polynomial ℤ) else 1 := by
        intro j
        by_cases hz : y j = 0 <;> simp [sign, hz]
      rw [binaryWeightOn, ← Finset.prod_const]
      simp only [hs, Finset.prod_filter]
    have hCompl : univ.filter (fun j => j ∉ J) = Jᶜ := by
      ext j
      simp
    rw [hJ, hCompl]
    have hs (j : ι) : 1 + X * sign (y j) = if y j = 0 then 1 + X else 1 - X := by
      by_cases hz : y j = 0 <;> simp [sign, hz, sub_eq_add_neg]
    simp only [hs, Finset.prod_ite, Finset.prod_const, binaryWeightOn]
    have hc : (Jᶜ.filter fun j => y j = 0).card =
        Jᶜ.card - (Jᶜ.filter fun j => y j ≠ 0).card := by
      have h : (Jᶜ.filter fun j => y j = 0).card +
          (Jᶜ.filter fun j => y j ≠ 0).card = Jᶜ.card :=
        Finset.card_filter_add_card_filter_not (s := Jᶜ) (fun j => y j = 0)
      omega
    rw [hc, mul_assoc]
  have hLhs :
      (D.card : Polynomial ℤ) * ∑ u ∈ affineBinaryFiber P J, X ^ binaryWeightOn Jᶜ u =
        ∑ u : ι → ZMod 2, term u * (if u ∈ P then (D.card : Polynomial ℤ) else 0) := by
    rw [Finset.mul_sum, affineBinaryFiber, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ P <;> by_cases hk : keeps u <;>
      simp [hu, hk, term, keeps, mul_comm]
  change (D.card : Polynomial ℤ) * ∑ u ∈ affineBinaryFiber P J, X ^ binaryWeightOn Jᶜ u =
    ∑ y ∈ D, (-1) ^ binaryWeightOn J y *
      (1 + X) ^ (Jᶜ.card - binaryWeightOn Jᶜ y) * (1 - X) ^ binaryWeightOn Jᶜ y
  rw [hLhs]
  simp_rw [← hCancel, Finset.mul_sum, mul_comm (term _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => hRhs y)

/-- Equation (7) for the five prescribed witness coordinates, with both sides
multiplied by 2⁷¹ so the equality is over the integer polynomial ring. -/
theorem puncture_witness_fiber_enumerator :
    let J := commonCoordinates.toFinset
    let D := binaryDualFinset binaryPunctureCode
    let X := (Polynomial.X : Polynomial ℤ)
    (2 : Polynomial ℤ) ^ 71 * (∑ u ∈ affineBinaryFiber binaryPunctureCode J,
      X ^ binaryWeightOn Jᶜ u) =
      ∑ y ∈ D, (-1) ^ binaryWeightOn J y *
        (1 + X) ^ (336 - binaryWeightOn Jᶜ y) * (1 - X) ^ binaryWeightOn Jᶜ y := by
  let D := binaryDualFinset binaryPunctureCode
  have hCompl : commonCoordinates.toFinsetᶜ.card = 336 := by native_decide
  have hCard : (binaryDualFinset binaryPunctureCode).card = 2 ^ 71 := by
    let e : ↥D ≃ ↥(binaryEuclideanDual binaryPunctureCode) :=
      Equiv.subtypeEquivRight (fun y => by simp [D, binaryDualFinset])
    let E := (dotProductEquiv (ZMod 2) (Fin 341)).ofSubmodule'
      binaryPunctureCode.dualAnnihilator
    calc
      D.card = Nat.card ↥D := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card ↥binaryPunctureCode.dualAnnihilator :=
        Nat.card_congr (e.trans E.toEquiv)
      _ = 2 ^ 71 := puncture_dual_parameters.2
  have h := binary_affine_weight_transform binaryPunctureCode commonCoordinates.toFinset
  dsimp only at h ⊢
  rw [hCard, hCompl, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end AffineEnumerator

end DumerZinovievDistanceFive.StabilizerCodes.Model

namespace DumerZinovievDistanceFive.StabilizerCodes

open DumerZinovievDistanceFive.StabilizerCodes.Model Polynomial
open Finset hiding restrict
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500

/-- Pascal coefficients for the finite comparison of the two formulas for
the Krawtchouk coefficients. -/
private def binomialCache : Vector (Vector ℤ 342) 342 :=
  Vector.ofFn fun n => Vector.ofFn fun j => (n.val.choose j.val : ℤ)

private def cachedChoose (n j : ℕ) : ℤ :=
  if hn : n < 342 then
    if hj : j < 342 then (binomialCache.get ⟨n, hn⟩).get ⟨j, hj⟩ else 0
  else 0

/-- The set counted by the weight-`w` coefficient of the puncture code. -/
noncomputable def binaryWordsOfWeight {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Submodule (ZMod 2) (ι → ZMod 2)) (w : ℕ) : Finset (ι → ZMod 2) :=
  (affineBinaryFiber P ∅).filter (fun u => weight u = w)

set_option maxHeartbeats 1400000 in
/-- The MacWilliams lower estimate for a length-341 binary code with the
specified dual cardinality and weight range. -/
theorem macwilliams_count_lower_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Submodule (ZMod 2) (ι → ZMod 2)) (hLength : Fintype.card ι = 341)
    (hCard : (binaryDualFinset P).card = 2 ^ 71)
    (hOnes : (1 : ι → ZMod 2) ∈ binaryEuclideanDual P)
    (hWeights : ∀ y ∈ binaryEuclideanDual P, y ≠ 0 → y ≠ 1 →
      32 ≤ weight y ∧ weight y ≤ 309)
    (k : Fin 171) :
    lowerEstimate (2 * k.val) ≤
      (2 : ℤ) ^ 71 * ((binaryWordsOfWeight P (2 * k.val)).card : ℤ) := by
  classical
  let w := 2 * k.val
  let D := binaryDualFinset P
  let xPoly : ℤ[X] := Polynomial.X
  let F := fun y : ι → ZMod 2 => ((1 + xPoly) ^ (341 - weight y) * (1 - xPoly) ^ weight y)
  let W := binaryWordsOfWeight P w
  have hNegCoeff (n j : ℕ) :
      ((1 - xPoly) ^ n).coeff j = (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
    change (((1 - Polynomial.X : ℤ[X]) ^ n).coeff j) = _
    rw [sub_eq_add_neg, add_comm, add_pow, finset_sum_coeff]
    have hTerm (l : ℕ) :
        ((-(Polynomial.X : ℤ[X])) ^ l * (1 : ℤ[X]) ^ (n - l) * (n.choose l : ℤ[X])).coeff j =
          (-1 : ℤ) ^ l * (if j = l then 1 else 0) * (n.choose l : ℤ) := by
      rw [one_pow, mul_one, show -(Polynomial.X : ℤ[X]) = C (-1) * Polynomial.X by simp,
        mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow]
    simp only [hTerm]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hne
      simp [Ne.symm hne]
    · intro hj
      have h : n < j := by simpa using hj
      simp [Nat.choose_eq_zero_of_lt h]
  have hBinomial (n j : ℕ) (hn : n < 342) (hj : j < 342) :
      cachedChoose n j = (n.choose j : ℤ) := by
    simp [cachedChoose, hn, hj, binomialCache, Vector.get_ofFn]
  have hTable : ∀ i : Fin 278, ∀ t : Fin 171,
      (krawtchoukTable[i.val + 32]!)[2 * t.val]! =
      ∑ j ∈ Finset.range (2 * t.val + 1), (-1 : ℤ) ^ j *
        cachedChoose (i.val + 32) j * cachedChoose (341 - (i.val + 32)) (2 * t.val - j) := by
    native_decide
  have hCoeff (y : ι → ZMod 2) (hlo : 32 ≤ weight y) (hhi : weight y ≤ 309) :
      (F y).coeff w = (krawtchoukTable[(weight y - 32) + 32]!)[w]! := by
    let i : Fin 278 := ⟨weight y - 32, by omega⟩
    have hi : i.val + 32 = weight y := by dsimp [i]; omega
    have ht := hTable i k
    change (krawtchoukTable[i.val + 32]!)[w]! = _ at ht
    change (F y).coeff w = (krawtchoukTable[i.val + 32]!)[w]!
    rw [ht]
    unfold F
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((1 - xPoly) ^ weight y).coeff a * ((1 + xPoly) ^ (341 - weight y)).coeff b)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hw : w ≤ 340 := by dsimp [w]; omega
    rw [hNegCoeff, hBinomial _ _ (by omega) (by omega),
      hBinomial _ _ (by omega) (by omega), hi]
    exact congrArg ((-1 : ℤ) ^ j * (weight y).choose j * ·)
      (coeff_one_add_X_pow ℤ _ _)
  have hMemD (y : ι → ZMod 2) : y ∈ D ↔ y ∈ binaryEuclideanDual P := by
    simp [D, binaryDualFinset]
  have hZero : (0 : ι → ZMod 2) ∈ D := by
    rw [hMemD]
    exact (binaryEuclideanDual P).zero_mem
  have hOne : (1 : ι → ZMod 2) ∈ D := by
    rw [hMemD]
    exact hOnes
  have hOneNeZero : (1 : ι → ZMod 2) ≠ 0 := by
    have hn : 0 < Fintype.card ι := by rw [hLength]; decide
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hn
    intro h
    have hj := congrFun h j
    exact (by decide : (1 : ZMod 2) ≠ 0) hj
  let R := (D.erase 0).erase 1
  have hOneMem : (1 : ι → ZMod 2) ∈ D.erase 0 := by
    rw [mem_erase]
    exact ⟨hOneNeZero, hOne⟩
  have hCardR : R.card = 2 ^ 71 - 2 := by
    change ((D.erase 0).erase 1).card = _
    rw [card_erase_of_mem hOneMem, card_erase_of_mem hZero, show D.card = 2 ^ 71 from hCard]
    omega
  have hRange (y : ι → ZMod 2) (hy : y ∈ R) :
      32 ≤ weight y ∧ weight y ≤ 309 := by
    simp only [R, mem_erase] at hy
    obtain ⟨hne₁, hne₀, hy⟩ := hy
    rw [hMemD] at hy
    exact hWeights y hy hne₀ hne₁
  have hSpecial (y : ι → ZMod 2) (hy : y = 0 ∨ y = 1) :
      (F y).coeff w = (Nat.choose 341 w : ℤ) := by
    rcases hy with rfl | rfl
    · have hw0 : weight (0 : ι → ZMod 2) = 0 := by simp [weight]
      simp [F, xPoly, hw0, coeff_one_add_X_pow]
    · have hw1 : weight (1 : ι → ZMod 2) = 341 := by simp [weight, hLength]
      have heven : (-1 : ℤ) ^ w = 1 := by
        dsimp [w]
        rw [pow_mul]
        norm_num
      simp [F, hw1, hNegCoeff, heven]
  have hTransform :
      ((D.card : ℤ[X]) * ∑ u ∈ affineBinaryFiber P ∅, xPoly ^ weight u) =
        ∑ y ∈ D, F y := by
    have H := binary_affine_weight_transform P (∅ : Finset ι)
    have hFull (u : ι → ZMod 2) : binaryWeightOn (∅ : Finset ι)ᶜ u = weight u := by
      simp [binaryWeightOn, weight]
    have hEmpty (u : ι → ZMod 2) : binaryWeightOn (∅ : Finset ι) u = 0 := by
      simp [binaryWeightOn]
    simp only [hFull, hEmpty, pow_zero, one_mul] at H
    simpa only [D, F, xPoly, compl_empty, card_univ, hLength] using H
  have hLhs : (∑ u ∈ affineBinaryFiber P ∅, xPoly ^ weight u).coeff w = (W.card : ℤ) := by
    rw [finset_sum_coeff]
    simp only [xPoly, coeff_X_pow]
    simp only [W, binaryWordsOfWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, eq_comm]
  have hCoeffSum := congrArg (fun p : ℤ[X] => p.coeff w) hTransform
  change ((D.card : ℤ[X]) * _).coeff w = (∑ y ∈ D, F y).coeff w at hCoeffSum
  have hDCard : D.card = 2 ^ 71 := hCard
  rw [coeff_natCast_mul, hLhs, finset_sum_coeff, hDCard, Nat.cast_pow, Nat.cast_ofNat] at hCoeffSum
  let i (y : ι → ZMod 2) : Fin 278 :=
    if h : weight y - 32 < 278 then ⟨weight y - 32, h⟩ else 0
  apply analytic_coefficient_estimate R i w W.card hCardR
  have hRest : (∑ y ∈ R, (F y).coeff w) =
      ∑ y ∈ R, (krawtchoukTable[(i y).val + 32]!)[w]! := by
    apply Finset.sum_congr rfl
    intro y hy
    obtain ⟨hlo, hhi⟩ := hRange y hy
    simpa [i, dif_pos (show weight y - 32 < 278 by omega)] using hCoeff y hlo hhi
  have hSplitZero := sum_erase_add D (fun y => (F y).coeff w) hZero
  have hSplitOne := sum_erase_add (D.erase 0) (fun y => (F y).coeff w) hOneMem
  change (∑ y ∈ D.erase 0, (F y).coeff w) + (F 0).coeff w =
    ∑ y ∈ D, (F y).coeff w at hSplitZero
  change (∑ y ∈ R, (F y).coeff w) + (F 1).coeff w =
    ∑ y ∈ D.erase 0, (F y).coeff w at hSplitOne
  rw [hSpecial 0 (Or.inl rfl)] at hSplitZero
  rw [hSpecial 1 (Or.inr rfl)] at hSplitOne
  rw [hRest] at hSplitOne
  linarith only [hCoeffSum, hSplitZero, hSplitOne]

/-- Equation (8) for the actual binary puncture code of the manuscript. -/
theorem analytic_count_lower_bound (k : Fin 171) :
    lowerEstimate (2 * k.val) ≤
      (2 : ℤ) ^ 71 * ((binaryWordsOfWeight binaryPunctureCode (2 * k.val)).card : ℤ) := by
  let P := binaryPunctureCode
  let D := binaryDualFinset P
  have hCard : D.card = 2 ^ 71 := by
    let e : ↥D ≃ ↥(binaryEuclideanDual P) :=
      Equiv.subtypeEquivRight (fun y => by simp [D, binaryDualFinset])
    let E := (dotProductEquiv (ZMod 2) (Fin 341)).ofSubmodule' P.dualAnnihilator
    calc
      D.card = Nat.card ↥D := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card ↥P.dualAnnihilator := Nat.card_congr (e.trans E.toEquiv)
      _ = 2 ^ 71 := puncture_dual_parameters.2
  have hOne : (1 : Fin 341 → ZMod 2) ∈ binaryEuclideanDual P := by
    let f := dotProductEquiv (ZMod 2) (Fin 341) (1 : Fin 341 → ZMod 2)
    change f ∈ P.dualAnnihilator
    apply (Submodule.mem_dualAnnihilator f).mpr
    intro u hu
    change (∑ j, 1 * u j) = 0
    simpa only [one_mul, mul_one] using all_ones_in_puncture_dual u hu
  exact macwilliams_count_lower_bound P (Fintype.card_fin 341) hCard hOne
    puncture_dual_weight_range k

set_option maxHeartbeats 1000000 in
/-- Proposition 3.3, using the coefficient estimate to obtain a support.
The distance is the minimum nonzero Hermitian-dual weight and is attained
outside the stabilizer label space. -/
theorem analytic_interval (k : Fin 171) :
    let n := 2 * k.val
    (if 132 ≤ n ∧ n ≤ 210 then 0 < lowerEstimate n else lowerEstimate n < 0) ∧
    (0 < lowerEstimate n →
      ∃ (T : Finset (Fin 341)) (d : ℕ),
        let D := parentCode.map (restrict T)
        IsAdmissible T ∧ T.card = n ∧ Module.finrank F4 D = 10 ∧
        T.card - 2 * Module.finrank F4 D = n - 20 ∧
        (∀ x ∈ D, IsDualWord conjugate D x) ∧ 5 ≤ d ∧ d ≤ 11 ∧
        (∀ y, IsDualWord conjugate D y → y ≠ 0 → d ≤ weight y) ∧
        ∃ y, IsDualWord conjugate D y ∧ weight y = d ∧ y ∉ D) := by
  let n := 2 * k.val
  refine ⟨analytic_interval_certificate.1 k, ?_⟩
  intro hPos
  have hRange : 132 ≤ n ∧ n ≤ 210 := by
    by_contra h
    have hs := analytic_interval_certificate.1 k
    rw [if_neg h] at hs
    exact (not_lt_of_ge hPos.le) hs
  have hCount := analytic_count_lower_bound k
  have hNonempty : (binaryWordsOfWeight binaryPunctureCode n).Nonempty := by
    apply card_pos.mp
    by_contra! h
    have hz : (binaryWordsOfWeight binaryPunctureCode n).card = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at hCount
    exact (not_lt_of_ge hCount) hPos
  have hMem {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : Submodule (ZMod 2) (ι → ZMod 2)) (w : ℕ)
      (hex : (binaryWordsOfWeight P w).Nonempty) :
      ∃ v ∈ P, weight v = w := by
    classical
    obtain ⟨v, hv⟩ := hex
    rw [binaryWordsOfWeight, Finset.mem_filter] at hv
    obtain ⟨hFiber, hWeight⟩ := hv
    rw [affineBinaryFiber, Finset.mem_filter] at hFiber
    exact ⟨v, hFiber.2.1, hWeight⟩
  obtain ⟨u, huP, huW⟩ := hMem binaryPunctureCode n hNonempty
  classical
  let T := binarySupport u
  let D := parentCode.map (restrict T)
  have hCard : T.card = n := huW
  have hAdm : IsAdmissible T := (binary_mem_iff_admissible u).mp huP
  have hSelf : ∀ x ∈ D, IsDualWord conjugate D x := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact (parent_projection_self_orthogonal T).mp hAdm x hx y hy
  have hRestrict {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : ι → F4) :
      weight (restrict A x) = (A.filter fun j => x j ≠ 0).card := by
    unfold weight
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      exact mem_filter.mpr ⟨j.property, (mem_filter.mp hj).2⟩
    · intro j _ l _ h
      exact Subtype.ext h
    · intro j hj
      exact ⟨⟨j, (mem_filter.mp hj).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩
  have hExtend {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (y : A → F4) :
      weight (extend A y) = weight y := by
    have hFilter : univ.filter (fun j => extend A y j ≠ 0) =
        A.filter (fun j => extend A y j ≠ 0) := by
      ext j
      by_cases hj : j ∈ A <;> simp [extend, hj]
    have hRoundTrip : restrict A (extend A y) = y := by
      funext j
      simp [restrict, extend, j.property]
    change (univ.filter _).card = _
    rw [hFilter, ← hRestrict A, hRoundTrip]
  have hPair {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : ι → F4) (y : A → F4) :
      hermitian conjugate x (extend A y) = hermitian conjugate (restrict A x) y := by
    unfold hermitian
    have hSum : (∑ j ∈ univ, x j * conjugate (extend A y j)) =
        ∑ j ∈ A, x j * conjugate (extend A y j) := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro j _ hj
      simp [extend, hj]
    rw [hSum, ← Finset.sum_attach A]
    apply Finset.sum_congr rfl
    intro j _
    simp [restrict, extend, j.property]
  have hLoss (x : Fin 341 → F4) : weight x ≤ weight (restrict T x) + (341 - n) := by
    rw [hRestrict]
    have hSub : univ.filter (fun j => x j ≠ 0) ⊆ (T.filter fun j => x j ≠ 0) ∪ Tᶜ := by
      intro j hj
      by_cases ht : j ∈ T
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, (mem_filter.mp hj).2⟩)
      · exact mem_union_right _ (mem_compl.mpr ht)
    exact (card_le_card hSub).trans (by
      have hc : Tᶜ.card = 341 - n := by rw [Finset.card_compl, Fintype.card_fin, hCard]
      rw [← hc]
      exact card_union_le _ _)
  have hDim : Module.finrank F4 D = 10 := by
    change Module.finrank F4 (parentCode.map (restrict T)) = 10
    rw [← LinearMap.range_domRestrict, ← parent_rank_and_distance.1]
    apply LinearMap.finrank_range_of_inj
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro x hx
    rw [LinearMap.mem_ker] at hx
    change restrict T x.val = 0 at hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra hn
    have h := hLoss x.val
    have hParent := parent_rank_and_distance.2.1 x.val x.property hn
    rw [hx, show weight (0 : T → F4) = 0 by simp [weight]] at h
    omega
  have hLower (y : T → F4) (hy : IsDualWord conjugate D y) (hne : y ≠ 0) :
      5 ≤ weight y := by
    have he : IsDualWord conjugate parentCode (extend T y) := fun x hx =>
      (hPair T x y).trans (hy _ ⟨x, hx, rfl⟩)
    have hn : extend T y ≠ 0 := by
      intro hz
      apply hne
      funext j
      have hj := congrFun hz j.val
      simpa [extend, j.property] using hj
    simpa only [hExtend T y] using parent_dual_distance _ he hn
  have hStab (y : T → F4) (hy : y ∈ D) (hne : y ≠ 0) : n - 101 ≤ weight y := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hnx : x ≠ 0 := by
      intro h
      apply hne
      simp [h]
    have hp := parent_rank_and_distance.2.1 x hx hnx
    have hl := hLoss x
    omega
  obtain ⟨S, _, hSC⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset T)) (n := 11) (by simp [hCard]; omega)
  let synd : (S → F4) →ₗ[F4] (Fin 10 → F4) :=
    { toFun := fun z i => ∑ j : S, parentH i j.val.val * z j
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  have hNotInj : ¬ Function.Injective synd := by
    intro h
    have hD := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hSC] at hD
    omega
  have hKer : synd.ker ≠ ⊥ := fun h => hNotInj (LinearMap.ker_eq_bot.mp h)
  have hzEx : ∃ z : S → F4, z ∈ synd.ker ∧ z ≠ 0 := by
    by_contra! h
    apply hKer
    apply bot_unique
    intro z hz
    rw [Submodule.mem_bot]
    exact h z hz
  obtain ⟨z, hz, hzNe⟩ := hzEx
  let v : T → F4 := fun j => conjugate (extend S z j)
  have hInvolution : ∀ a : F4, conjugate (conjugate a) = a := by decide
  have hVNonzero : v ≠ 0 := by
    intro h
    apply hzNe
    funext j
    have hj := congrArg conjugate (congrFun h j.val)
    simpa [v, extend, j.property, hInvolution] using hj
  have hVW : weight v ≤ 11 := by
    unfold weight
    have hSub : univ.filter (fun j => v j ≠ 0) ⊆ S := by
      intro j hj
      by_contra hn
      exact (mem_filter.mp hj).2 (by simp [v, extend, hn])
    exact (card_le_card hSub).trans_eq hSC
  have hVDual : IsDualWord conjugate D v := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    change (∑ j : T, parentEncode a j * conjugate (conjugate (extend S z j))) = 0
    simp only [hInvolution]
    have hSum : (∑ j ∈ (univ : Finset T), parentEncode a j * extend S z j) =
        ∑ j ∈ S, parentEncode a j * extend S z j := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro j _ hj
      simp [extend, hj]
    rw [hSum, ← Finset.sum_attach S]
    rw [← Finset.univ_eq_attach S]
    have hTerm (j : S) : extend S z j.val = z j := by
      simp [extend, j.property]
    simp only [hTerm]
    change (∑ j : S, (∑ i, a i * parentH i j.val.val) * z j) = 0
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hi := congrFun (LinearMap.mem_ker.mp hz) i
    change (∑ j : S, parentH i j.val.val * z j) = 0 at hi
    rw [← Finset.mul_sum, hi, mul_zero]
  have hdEx : ∃ d, ∃ y : T → F4, IsDualWord conjugate D y ∧ y ≠ 0 ∧ weight y = d :=
    ⟨weight v, v, hVDual, hVNonzero, rfl⟩
  let d := Nat.find hdEx
  obtain ⟨y, hy, hyNe, hyW⟩ := Nat.find_spec hdEx
  have hd (a : T → F4) (ha : IsDualWord conjugate D a) (haNe : a ≠ 0) :
      d ≤ weight a := Nat.find_min' hdEx ⟨a, ha, haNe, rfl⟩
  have hDUpper := (hd v hVDual hVNonzero).trans hVW
  refine ⟨T, d, hAdm, hCard, hDim, by rw [hCard, hDim], hSelf,
    (by change 5 ≤ Nat.find hdEx; rw [← hyW]; exact hLower y hy hyNe),
    hDUpper, hd, y, hy, hyW, ?_⟩
  intro hyIn
  have hs := hStab y hyIn hyNe
  omega

end DumerZinovievDistanceFive.StabilizerCodes

/-! ## Theme results: StabilizerCodes -/

/-! Pauli operators, complex stabilizer spaces, dimensions and distances of the constructed codes. -/

namespace DumerZinovievDistanceFive.StabilizerCodes

open DumerZinovievDistanceFive.StabilizerCodes.Model Polynomial
open Finset hiding restrict
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500

/-- A ten-dimensional quaternary stabilizer label space has binary rank twenty. -/
theorem binary_label_rank (T : Finset (Fin 341))
    (hDim : Module.finrank F4 (parentCode.map (restrict T)) = 10) :
    Module.finrank (ZMod 2) (parentCode.map (restrict T)) = 20 := by
  have hF : Module.finrank (ZMod 2) F4 = 2 := by
    rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (1 : ZMod 2) 1), Fintype.card_fin]
  rw [← Module.finrank_mul_finrank (ZMod 2) F4, hF, hDim]

/-- The binary symplectic pairing on Pauli labels gives exactly the
Hermitian dual for a quaternary-linear label space. -/
theorem hermitian_dual_iff_symplectic {ι : Type} [Fintype ι]
    (D : Submodule F4 (ι → F4)) (y : ι → F4) :
    IsDualWord conjugate D y ↔
      ∀ x ∈ D, (∑ j, ((x j).re * (y j).im + (x j).im * (y j).re)) = 0 := by
  let I : F4 →ₗ[ZMod 2] ZMod 2 := QuadraticAlgebra.imₗ 1 1
  have hSymbol : ∀ a b : F4,
      (a * conjugate b).im = a.re * b.im + a.im * b.re := by decide
  have hPair (x : ι → F4) :
      I (hermitian conjugate x y) = ∑ j, ((x j).re * (y j).im + (x j).im * (y j).re) := by
    unfold hermitian
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => hSymbol (x j) (y j))
  constructor
  · intro h x hx
    rw [← hPair, h x hx, map_zero]
  · intro h x hx
    have h₁ : (hermitian conjugate x y).im = 0 := (hPair x).trans (h x hx)
    have h₂ : (omega4 * hermitian conjugate x y).im = 0 := by
      have he : hermitian conjugate (omega4 • x) y = omega4 * hermitian conjugate x y := by
        simp [hermitian, Finset.mul_sum, mul_assoc]
      rw [← he]
      exact (hPair (omega4 • x)).trans (h _ (D.smul_mem omega4 hx))
    exact (by decide : ∀ a : F4, a.im = 0 → (omega4 * a).im = 0 → a = 0) _ h₁ h₂


abbrev Bits (ι : Type) := ι → ZMod 2
abbrev States (ι : Type) := Bits ι → ℂ

private def bitDot {ι : Type} [Fintype ι] (a b : Bits ι) : ZMod 2 :=
  ∑ j, a j * b j

private def bitSign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

/-- The binary symplectic pairing, expressed using the two components of GF(4). -/
def pauliPairing {ι : Type} [Fintype ι] (a b : ι → F4) : ZMod 2 :=
  bitDot (fun j => (a j).re) (fun j => (b j).im) +
    bitDot (fun j => (a j).im) (fun j => (b j).re)

/-- The Pauli of a label, with single-qubit representatives
`I, X, Z, Y` for `0, 1, ω, ω²`. The scalar fixes a phase for the word
so that its square is the identity. -/
noncomputable def pauli {ι : Type} [Fintype ι] (a : ι → F4) :
    Module.End ℂ (States ι) where
  toFun ψ t :=
    let x : Bits ι := fun j => (a j).re
    let z : Bits ι := fun j => (a j).im
    (if bitDot z x = 0 then 1 else -Complex.I) * bitSign (bitDot z t) * ψ (t + x)
  map_add' ψ φ := by
    funext t
    simp only [Pi.add_apply, mul_add]
  map_smul' c ψ := by
    funext t
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The Pauli operators are involutions, and their commutator phase is the
binary symplectic pairing. -/
theorem pauli_involution_and_commutation {ι : Type} [Fintype ι] (a b : ι → F4) :
    (∀ ψ, pauli a (pauli a ψ) = ψ) ∧
    ∀ ψ, pauli a (pauli b ψ) = bitSign (pauliPairing a b) • pauli b (pauli a ψ) := by
  have hAdd (z t x : Bits ι) : bitDot z (t + x) = bitDot z t + bitDot z x := by
    simp only [bitDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hComm (x z : Bits ι) : bitDot x z = bitDot z x := by
    simp only [bitDot, mul_comm]
  have hzero (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
  have hSign (p q : ZMod 2) : bitSign (p + q) = bitSign p * bitSign q := by
    rcases hzero p with rfl | rfl <;> rcases hzero q with rfl | rfl
    · simp [bitSign]
    · simp [bitSign]
    · simp [bitSign]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]
      norm_num [bitSign]
  have hSq (p : ZMod 2) : (bitSign p)^2 = 1 := by
    rcases hzero p with rfl | rfl <;> norm_num [bitSign]
  have hPhase (p : ZMod 2) :
      ((if p = 0 then 1 else -Complex.I) : ℂ)^2 * bitSign p = 1 := by
    rcases hzero p with rfl | rfl
    · simp [bitSign]
    · norm_num [bitSign, Complex.I_sq]
  let x : Bits ι := fun j => (a j).re
  let z : Bits ι := fun j => (a j).im
  let u : Bits ι := fun j => (b j).re
  let v : Bits ι := fun j => (b j).im
  let c : ℂ := if bitDot z x = 0 then 1 else -Complex.I
  let d : ℂ := if bitDot v u = 0 then 1 else -Complex.I
  constructor
  · intro ψ
    funext t
    change c * bitSign (bitDot z t) * (c * bitSign (bitDot z (t + x)) * ψ ((t+x)+x)) = ψ t
    have hx : x + x = 0 := by
      funext j
      exact (by decide : ∀ h : ZMod 2, h + h = 0) (x j)
    rw [add_assoc, hx, add_zero, hAdd, hSign]
    calc
      _ = (c^2 * bitSign (bitDot z x)) * (bitSign (bitDot z t))^2 * ψ t := by ring
      _ = ψ t := by rw [hPhase (bitDot z x), hSq, one_mul, one_mul]
  · intro ψ
    funext t
    change c * bitSign (bitDot z t) * (d * bitSign (bitDot v (t + x)) * ψ ((t+x)+u)) =
      bitSign (bitDot x v + bitDot z u) *
        (d * bitSign (bitDot v t) * (c * bitSign (bitDot z (t + u)) * ψ ((t+u)+x)))
    rw [hAdd, hAdd, hSign, hSign, hSign, hComm x v, add_right_comm t u x]
    calc
      _ = c * bitSign (bitDot z t) * (d * (bitSign (bitDot v t) * bitSign (bitDot v x)) *
          ψ ((t+x)+u)) * (bitSign (bitDot z u))^2 := by rw [hSq, mul_one]
      _ = _ := by ring

private def pairingFunctional {ι : Type} [Fintype ι] (b : ι → F4) :
    (ι → F4) →ₗ[ZMod 2] ZMod 2 where
  toFun a := pauliPairing a b
  map_add' a a' := by
    simp only [pauliPairing, bitDot, Pi.add_apply, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [RingHom.id_apply, pauliPairing, bitDot, Pi.smul_apply, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_add]

/-- Every binary linear functional on the quaternary label space is
symplectic pairing against a Pauli label. -/
theorem pauli_pairing_represents_functional {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → F4) →ₗ[ZMod 2] ZMod 2) :
    ∃ b, ∀ a, pauliPairing a b = f a := by
  let e (j : ι) : ι → F4 := Pi.single j 1
  let g (j : ι) : ι → F4 := Pi.single j omega4
  let b : ι → F4 := fun j => ⟨f (g j), f (e j)⟩
  refine ⟨b, fun a => ?_⟩
  have hSymbol : ∀ z : F4, z.re • (1 : F4) + z.im • omega4 = z := by decide
  have hExpand : a = ∑ j, ((a j).re • e j + (a j).im • g j) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simpa [e, g] using (hSymbol (a j)).symm
    · intro l _ hlj
      simp [e, g, Ne.symm hlj]
    · simp
  calc
    pauliPairing a b = ∑ j, ((a j).re * f (e j) + (a j).im * f (g j)) := by
      simp only [pauliPairing, bitDot, Finset.sum_add_distrib, b]
    _ = f (∑ j, ((a j).re • e j + (a j).im • g j)) := by
      simp only [map_sum, map_add, map_smul, smul_eq_mul]
    _ = f a := congrArg f hExpand.symm

/-- The simultaneous fixed space of the phase-normalized basis Paulis. -/
noncomputable def pauliFixedSpace {ι β : Type} [Fintype ι] (b : β → ι → F4)
    (s : Finset β) : Submodule ℂ (States ι) :=
  ⨅ i ∈ s, (pauli (b i) - 1).ker

theorem mem_pauliFixedSpace {ι β : Type} [Fintype ι] (b : β → ι → F4)
    (s : Finset β) (ψ : States ι) :
    ψ ∈ pauliFixedSpace b s ↔ ∀ i ∈ s, pauli (b i) ψ = ψ := by
  simp [pauliFixedSpace, sub_eq_zero]

/-- An involution splits into its plus and minus subspaces. A second
involution that anticommutes with it exchanges the two subspaces. -/
private theorem finrank_fixed_involution {M : Type} [AddCommGroup M]
    [Module ℂ M] [FiniteDimensional ℂ M]
    (A B : Module.End ℂ M) (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x)
    (hAB : ∀ x, A (B x) = - B (A x)) :
    2 * Module.finrank ℂ (A - 1).ker = Module.finrank ℂ M := by
  let P : Module.End ℂ M := (1 / 2 : ℂ) • (1 + A)
  let plus := (A - 1).ker
  let minus := (A + 1).ker
  have hp (x : M) : x ∈ plus ↔ A x = x := by
    simp [plus, sub_eq_zero]
  have hm (x : M) : x ∈ minus ↔ A x = -x := by
    simp [minus, add_eq_zero_iff_eq_neg]
  have hP (x : M) : P x = (1 / 2 : ℂ) • (x + A x) := rfl
  have hRange : P.range = plus := by
    ext x
    rw [LinearMap.mem_range, hp]
    constructor
    · rintro ⟨y, rfl⟩
      rw [hP, map_smul, map_add, hA, add_comm]
    · intro hx
      refine ⟨x, ?_⟩
      rw [hP, hx]
      module
  have hKer : P.ker = minus := by
    ext x
    rw [LinearMap.mem_ker, hm, hP, smul_eq_zero]
    norm_num
    rw [add_comm, add_eq_zero_iff_eq_neg]
  have hPlus (x : plus) : B x.val ∈ minus := by
    rw [hm, hAB, (hp x.val).mp x.property]
  have hMinus (x : minus) : B x.val ∈ plus := by
    rw [hp, hAB, (hm x.val).mp x.property, map_neg, neg_neg]
  let e : plus ≃ₗ[ℂ] minus :=
    { toFun := fun x => ⟨B x.val, hPlus x⟩
      invFun := fun x => ⟨B x.val, hMinus x⟩
      left_inv := fun x => Subtype.ext (hB x.val)
      right_inv := fun x => Subtype.ext (hB x.val)
      map_add' := fun x y => Subtype.ext (B.map_add x.val y.val)
      map_smul' := fun c x => Subtype.ext (B.map_smul c x.val) }
  have hRank := P.finrank_range_add_finrank_ker
  rw [hRange, hKer, ← e.finrank_eq] at hRank
  exact (two_mul _).trans hRank

/-- A simultaneous Pauli fixed space has the expected dimension when the
independent, commuting generators have dual labels that flip one sign each. -/
theorem pauli_fixed_space_dimension {ι β : Type}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (b dual : β → ι → F4)
    (hComm : ∀ i j, pauliPairing (b i) (b j) = 0)
    (hDual : ∀ i j, pauliPairing (b i) (dual j) = if i = j then 1 else 0) :
    Module.finrank ℂ (pauliFixedSpace b Finset.univ) =
      2 ^ (Fintype.card ι - Fintype.card β) := by
  let Q := pauliFixedSpace b
  have hMem (s : Finset β) (ψ : States ι) :
      ψ ∈ Q s ↔ ∀ i ∈ s, pauli (b i) ψ = ψ := mem_pauliFixedSpace b s ψ
  have hTotal : ∀ s : Finset β,
      2 ^ s.card * Module.finrank ℂ (Q s) = 2 ^ Fintype.card ι := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hTop : Q ∅ = ⊤ := by ext ψ; simp [hMem]
      rw [hTop, Finset.card_empty, pow_zero, one_mul, finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card]
    | @insert i s hi ih =>
      let V := Q s
      have hAImage (ψ : V) : pauli (b i) ψ.val ∈ V := by
        apply (hMem s _).mpr
        intro j hj
        rw [(pauli_involution_and_commutation (b j) (b i)).2, hComm, show bitSign 0 = 1 by rfl,
          one_smul, (hMem s ψ.val).mp ψ.property j hj]
      have hBImage (ψ : V) : pauli (dual i) ψ.val ∈ V := by
        apply (hMem s _).mpr
        intro j hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        rw [(pauli_involution_and_commutation (b j) (dual i)).2, hDual, if_neg hji,
          show bitSign 0 = 1 by rfl, one_smul, (hMem s ψ.val).mp ψ.property j hj]
      let A : Module.End ℂ V := ((pauli (b i)).comp V.subtype).codRestrict V hAImage
      let B : Module.End ℂ V := ((pauli (dual i)).comp V.subtype).codRestrict V hBImage
      have hA (ψ : V) : A (A ψ) = ψ :=
        Subtype.ext ((pauli_involution_and_commutation (b i) (b i)).1 ψ.val)
      have hB (ψ : V) : B (B ψ) = ψ :=
        Subtype.ext ((pauli_involution_and_commutation (dual i) (dual i)).1 ψ.val)
      have hAB (ψ : V) : A (B ψ) = - B (A ψ) := by
        apply Subtype.ext
        change pauli (b i) (pauli (dual i) ψ.val) = -pauli (dual i) (pauli (b i) ψ.val)
        rw [(pauli_involution_and_commutation (b i) (dual i)).2, hDual, if_pos rfl,
          show bitSign 1 = -1 by norm_num [bitSign], neg_one_smul]
      let W := (A - 1).ker
      have hW (ψ : V) : ψ ∈ W ↔ pauli (b i) ψ.val = ψ.val := by
        change (A - 1) ψ = 0 ↔ _
        simp only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
        exact Subtype.ext_iff
      have hQMap : W.map V.subtype = Q (insert i s) := by
        ext ψ
        rw [Submodule.mem_map, hMem]
        constructor
        · rintro ⟨φ, hφ, rfl⟩ j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact (hW φ).mp hφ
          · exact (hMem s φ.val).mp φ.property j hj
        · intro hψ
          have hV : ψ ∈ V := (hMem s _).mpr
            (fun j hj => hψ j (Finset.mem_insert_of_mem hj))
          exact ⟨⟨ψ, hV⟩, (hW _).mpr (hψ i (Finset.mem_insert_self _ _)), rfl⟩
      have hDim : Module.finrank ℂ (Q (insert i s)) = Module.finrank ℂ W := by
        rw [← hQMap, ← LinearMap.range_domRestrict]
        exact LinearMap.finrank_range_of_inj (V.subtype_injective.comp W.subtype_injective)
      rw [Finset.card_insert_of_notMem hi, hDim, pow_succ, mul_assoc]
      rw [finrank_fixed_involution A B hA hB hAB]
      exact ih
  have hRank := hTotal Finset.univ
  rw [Finset.card_univ] at hRank
  have hle : Fintype.card β ≤ Fintype.card ι := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hRank]
    have hPos : 0 < Module.finrank ℂ (Q Finset.univ) := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hRank
      exact (Nat.ne_of_gt (pow_pos (by decide : 0 < (2 : ℕ)) _)) hRank.symm
    exact Nat.le_mul_of_pos_right _ hPos
  have he : 2 ^ Fintype.card ι =
      2 ^ Fintype.card β * 2 ^ (Fintype.card ι - Fintype.card β) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) (hRank.trans he)

/-- Inner product in the computational basis, conjugate-linear in the first argument. -/
noncomputable def stateInner {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ ψ : States ι) : ℂ := ∑ t, star (φ t) * ψ t

/-- The phase-normalized Pauli preserves the complex inner product. -/
theorem pauli_preserves_inner {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → F4) (φ ψ : States ι) :
    stateInner (pauli a φ) (pauli a ψ) = stateInner φ ψ := by
  let x : Bits ι := fun j => (a j).re
  let z : Bits ι := fun j => (a j).im
  let c : ℂ := if bitDot z x = 0 then 1 else -Complex.I
  have hc : star c * c = 1 := by
    dsimp only [c]
    split
    · simp
    · simp
  have hs (b : ZMod 2) : star (bitSign b) * bitSign b = 1 := by
    unfold bitSign
    split <;> simp
  unfold stateInner
  calc
    _ = ∑ t : Bits ι, star (φ (t + x)) * ψ (t + x) := by
      apply Finset.sum_congr rfl
      intro t _
      let d := bitSign (bitDot z t)
      change star (c * d * φ (t + x)) * (c * d * ψ (t + x)) = _
      simp only [star_mul]
      calc
        _ = (star c * c) * (star d * d) * (star (φ (t + x)) * ψ (t + x)) := by ring
        _ = _ := by rw [hc, hs, one_mul, one_mul]
    _ = _ := Equiv.sum_comp (Equiv.addRight x) (fun t => star (φ t) * ψ t)

/-- A binary basis of the quaternary label space. -/
noncomputable def stabilizerBasis {ι : Type} [Fintype ι]
    (D : Submodule F4 (ι → F4)) :=
  Module.finBasis (ZMod 2) (D.restrictScalars (ZMod 2))

/-- The actual complex code subspace fixed by the Paulis of the binary basis. -/
noncomputable def stabilizerSpace {ι : Type} [Fintype ι] (D : Submodule F4 (ι → F4)) :
    Submodule ℂ (States ι) :=
  pauliFixedSpace (fun i => (stabilizerBasis D i).val) Finset.univ

set_option maxHeartbeats 900000 in
/-- The Hermitian construction on complex states. The common eigenspace has
the claimed dimension, dual labels preserve it, and any non-dual label
takes it into the orthogonal complement. A dual label outside the
stabilizer acts nontrivially on the code. -/
theorem hermitian_stabilizer_on_states {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Submodule F4 (ι → F4)) (hSelf : ∀ x ∈ D, IsDualWord conjugate D x) :
    let Q := stabilizerSpace D
    Module.finrank ℂ Q = 2 ^ (Fintype.card ι - 2 * Module.finrank F4 D) ∧
    (∀ y, IsDualWord conjugate D y → ∀ ψ ∈ Q, pauli y ψ ∈ Q) ∧
    (∀ y, ¬IsDualWord conjugate D y → ∀ φ ∈ Q, ∀ ψ ∈ Q,
      stateInner φ (pauli y ψ) = 0) ∧
    (∀ y, IsDualWord conjugate D y → y ∉ D →
      ¬∃ c : ℂ, ∀ ψ ∈ Q, pauli y ψ = c • ψ) := by
  classical
  let C := D.restrictScalars (ZMod 2)
  let r := Module.finrank (ZMod 2) C
  let b : Module.Basis (Fin r) (ZMod 2) C := stabilizerBasis D
  let a : Fin r → ι → F4 := fun i => (b i).val
  let Q := stabilizerSpace D
  have hMem (ψ : States ι) : ψ ∈ Q ↔ ∀ i, pauli (a i) ψ = ψ := by
    change ψ ∈ pauliFixedSpace a Finset.univ ↔ _
    simp [mem_pauliFixedSpace]
  have hDual (y : ι → F4) :
      IsDualWord conjugate D y ↔ ∀ x ∈ D, pauliPairing x y = 0 := by
    simpa only [pauliPairing, bitDot, Finset.sum_add_distrib] using
      hermitian_dual_iff_symplectic D y
  have hBasis (y : ι → F4) :
      IsDualWord conjugate D y ↔ ∀ i, pauliPairing (a i) y = 0 := by
    rw [hDual]
    constructor
    · intro h i
      exact h _ (b i).property
    · intro h x hx
      let v : C := ⟨x, hx⟩
      let f := (pairingFunctional y).comp C.subtype
      have hz : f v = 0 := by
        rw [← b.sum_repr v, map_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [map_smul]
        change b.repr v i • pauliPairing (a i) y = 0
        rw [h, smul_zero]
      exact hz
  have hComm : ∀ i j, pauliPairing (a i) (a j) = 0 :=
    fun i j => (hBasis (a j)).mp (hSelf (a j) (b j).property) i
  have hProbe : ∀ j, ∃ y, ∀ i, pauliPairing (a i) y = if i = j then 1 else 0 := by
    intro j
    obtain ⟨f, hf⟩ := LinearMap.exists_extend (b.coord j)
    obtain ⟨y, hy⟩ := pauli_pairing_represents_functional f
    refine ⟨y, fun i => ?_⟩
    have he := LinearMap.congr_fun hf (b i)
    change f (a i) = b.coord j (b i) at he
    rw [hy, he, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  choose dual hDualProbe using hProbe
  have hRank : Module.finrank ℂ Q = 2 ^ (Fintype.card ι - 2 * Module.finrank F4 D) := by
    have h := pauli_fixed_space_dimension a dual hComm (fun i j => hDualProbe j i)
    rw [Fintype.card_fin] at h
    have hF : Module.finrank (ZMod 2) F4 = 2 := by
      rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (1 : ZMod 2) 1), Fintype.card_fin]
    have hr : r = 2 * Module.finrank F4 D := by
      change Module.finrank (ZMod 2) D = _
      rw [← Module.finrank_mul_finrank (ZMod 2) F4, hF]
    calc
      Module.finrank ℂ Q = 2 ^ (Fintype.card ι - r) := h
      _ = _ := by rw [hr]
  have hStable (y : ι → F4) (hy : IsDualWord conjugate D y) (ψ : States ι) (hψ : ψ ∈ Q) :
      pauli y ψ ∈ Q := by
    apply (hMem _).mpr
    intro i
    rw [(pauli_involution_and_commutation (a i) y).2, (hBasis y).mp hy i,
      show bitSign 0 = 1 by rfl, one_smul, (hMem _).mp hψ i]
  refine ⟨hRank, hStable, ?_, ?_⟩
  · intro y hy φ hφ ψ hψ
    obtain ⟨i, hi⟩ : ∃ i, pauliPairing (a i) y = 1 := by
      by_contra! h
      apply hy
      apply (hBasis _).mpr
      intro i
      exact (by decide : ∀ t : ZMod 2, t ≠ 1 → t = 0) _ (h i)
    have hAnti : pauli (a i) (pauli y ψ) = -pauli y ψ := by
      rw [(pauli_involution_and_commutation (a i) y).2, hi, show bitSign 1 = -1 by norm_num [bitSign],
        neg_one_smul, (hMem _).mp hψ i]
    have hin := pauli_preserves_inner (a i) φ (pauli y ψ)
    rw [(hMem _).mp hφ i, hAnti] at hin
    simp only [stateInner, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hin
    unfold stateInner
    linear_combination -hin / 2
  · intro y _hy hyD hScalar
    obtain ⟨c, hc⟩ := hScalar
    obtain ⟨f, hf, hfy⟩ := LinearMap.exists_extend_of_notMem (0 : C →ₗ[ZMod 2] ZMod 2) hyD 1
    obtain ⟨z, hz⟩ := pauli_pairing_represents_functional f
    have hzy : pauliPairing y z = 1 := (hz y).trans hfy
    have hzDual : IsDualWord conjugate D z := by
      apply (hBasis _).mpr
      intro i
      rw [hz]
      exact LinearMap.congr_fun hf (b i)
    have hQpos : 0 < Module.finrank ℂ Q := by rw [hRank]; positivity
    obtain ⟨φ, hφ⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp hQpos
    have hAnti := (pauli_involution_and_commutation y z).2 φ.val
    rw [hzy, show bitSign 1 = -1 by norm_num [bitSign], neg_one_smul] at hAnti
    rw [hc _ (hStable z hzDual _ φ.property), hc _ φ.property, map_smul] at hAnti
    have hzero : c • pauli z φ.val = 0 := by
      have hh : (2 : ℂ) • (c • pauli z φ.val) = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact hAnti
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    have hφVal : φ.val ≠ 0 := fun e => hφ (Subtype.ext e)
    have hzNonzero : pauli z φ.val ≠ 0 := by
      intro he
      have hi := (pauli_involution_and_commutation z z).1 φ.val
      rw [he, map_zero] at hi
      exact hφVal hi.symm
    have hcZero := (smul_eq_zero.mp hzero).resolve_right hzNonzero
    have hzeroY := hc _ φ.property
    rw [hcZero, zero_smul] at hzeroY
    have hi := (pauli_involution_and_commutation y y).1 φ.val
    rw [hzeroY, map_zero] at hi
    exact hφVal hi.symm

/-- For a pure distance-`d` code every nonidentity Pauli of smaller weight
takes the code to its orthogonal complement. At weight `d` a Pauli
preserves the code and is not a scalar on it. -/
def HasPurePauliDistance {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Submodule ℂ (States ι)) (d : ℕ) : Prop :=
  (∀ y : ι → F4, y ≠ 0 → weight y < d →
    ∀ φ ∈ Q, ∀ ψ ∈ Q, stateInner φ (pauli y ψ) = 0) ∧
  (∃ y : ι → F4, weight y = d ∧ (∀ ψ ∈ Q, pauli y ψ ∈ Q) ∧
    ¬∃ c : ℂ, ∀ ψ ∈ Q, pauli y ψ = c • ψ)

/-- Proposition 3.2 on the complex code subspace for the masks in Table 8. -/
theorem complex_explicit_family (k : Fin 99) :
    let n := 132 + 2 * k.val
    let T := retained (appendixMask k)
    let D := parentCode.map (DumerZinovievDistanceFive.StabilizerCodes.Model.restrict T)
    let Q := stabilizerSpace D
    let v := DumerZinovievDistanceFive.StabilizerCodes.Model.restrict T commonWitness
    Module.finrank ℂ Q = 2 ^ (n - 20) ∧ HasPurePauliDistance Q 5 ∧
    (∀ ψ ∈ Q, pauli v ψ ∈ Q) ∧ (¬∃ c : ℂ, ∀ ψ ∈ Q, pauli v ψ = c • ψ) := by
  obtain ⟨_, _, _, _, _, hCard, hDim, hSelf, hLower, hv, hw, hOutside⟩ :=
    explicit_family k
  obtain ⟨hRank, hStable, hOrth, hLogical⟩ := hermitian_stabilizer_on_states _ hSelf
  refine ⟨?_, ⟨?_, ⟨_, hw, hStable _ hv, hLogical _ hv hOutside⟩⟩,
    hStable _ hv, hLogical _ hv hOutside⟩
  · rw [Fintype.card_coe, hCard, hDim] at hRank
    exact hRank
  · intro y hne hlt
    exact hOrth y (fun hy => (not_lt_of_ge (hLower y hy hne)) hlt)

/-- Proposition 3.3 on the complex code obtained from a support supplied by
the positive MacWilliams bound. -/
theorem complex_analytic_interval (k : Fin 171)
    (hPos : 0 < lowerEstimate (2 * k.val)) :
    ∃ (T : Finset (Fin 341)) (d : ℕ),
      let D := parentCode.map (DumerZinovievDistanceFive.StabilizerCodes.Model.restrict T)
      let Q := stabilizerSpace D
      T.card = 2 * k.val ∧ Module.finrank ℂ Q = 2 ^ (2 * k.val - 20) ∧
      5 ≤ d ∧ d ≤ 11 ∧ HasPurePauliDistance Q d := by
  obtain ⟨T, d, _, hCard, hDim, _, hSelf, hLo, hHi, hLower, v, hv, hw, hOutside⟩ :=
    (analytic_interval k).2 hPos
  obtain ⟨hRank, hStable, hOrth, hLogical⟩ := hermitian_stabilizer_on_states _ hSelf
  rw [Fintype.card_coe, hCard, hDim] at hRank
  refine ⟨T, d, hCard, hRank, hLo, hHi, ?_, ⟨v, hw, hStable v hv, hLogical v hv hOutside⟩⟩
  intro y hne hlt
  exact hOrth y (fun hy => (not_lt_of_ge (hLower y hy hne)) hlt)

/-- The ten rows of Hₜ and their ω multiples give the binary basis in Proposition 3.2. -/
theorem explicit_stabilizer_basis (k : Fin 99) :
    let T := retained (appendixMask k)
    let D := parentCode.map (restrict T)
    ∃ basis : Module.Basis (Fin 2 × Fin 10) (ZMod 2) (D.restrictScalars (ZMod 2)),
      (∀ (p : Fin 2 × Fin 10) (j : T), (basis p).val j =
        (![1, omega4] : Fin 2 → F4) p.1 * parentH p.2 j.val) ∧
      Module.finrank ℂ (pauliFixedSpace (fun i => (basis i).val) Finset.univ) =
        2 ^ (132 + 2 * k.val - 20) := by
  classical
  let T := retained (appendixMask k)
  let D := parentCode.map (restrict T)
  let L := (restrict T).comp parentEncode
  have hRange : LinearMap.range L = D := LinearMap.range_comp _ _
  obtain ⟨_, _, _, _, _, hCard, hDim, hSelf, _⟩ := explicit_family k
  have hKer := LinearMap.finrank_range_add_finrank_ker L
  rw [hRange, show Module.finrank F4 D = 10 from hDim,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hKer
  have hInj : Function.Injective L := LinearMap.ker_eq_bot.mp <|
    Submodule.finrank_eq_zero.mp (by omega)
  let equ := ((LinearEquiv.ofInjective L hInj).trans (LinearEquiv.ofEq _ _ hRange)).restrictScalars (ZMod 2)
  let b := (QuadraticAlgebra.basis (1 : ZMod 2) 1).smulTower (Pi.basisFun F4 (Fin 10))
  let basis : Module.Basis (Fin 2 × Fin 10) (ZMod 2) (D.restrictScalars (ZMod 2)) := b.map equ
  refine ⟨basis, ?_, ?_⟩
  · intro p j
    have hScalar : (QuadraticAlgebra.basis (1 : ZMod 2) 1) p.1 =
        (![1, omega4] : Fin 2 → F4) p.1 := by
      apply (QuadraticAlgebra.basis (1 : ZMod 2) 1).repr.injective
      rw [Module.Basis.repr_self]
      ext j
      generalize p.1 = i
      fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.basis_repr_apply, omega4]
      all_goals rfl
    change L (b p) j = _
    rw [show b p = (QuadraticAlgebra.basis (1 : ZMod 2) 1) p.1 •
      Pi.basisFun F4 (Fin 10) p.2 from Module.Basis.smulTower_apply _ _ _, map_smul, hScalar]
    change _ * (∑ i, (Pi.basisFun F4 (Fin 10) p.2) i * parentH i j.val) = _
    simp [Pi.basisFun_apply, Pi.single_apply]
  · let a := fun i => (basis i).val
    have hComm : ∀ i j, pauliPairing (a i) (a j) = 0 := by
      intro i j
      have h := (hermitian_dual_iff_symplectic D (a j)).mp (hSelf _ (basis j).property)
      change (∑ t : T, (a i t).re * (a j t).im) + (∑ t : T, (a i t).im * (a j t).re) = 0
      rw [← Finset.sum_add_distrib]
      exact h _ (basis i).property
    have hProbe : ∀ j, ∃ y, ∀ i, pauliPairing (a i) y = if i = j then 1 else 0 := by
      intro j
      obtain ⟨f, hf⟩ := LinearMap.exists_extend (p := D.restrictScalars (ZMod 2)) (basis.coord j)
      obtain ⟨y, hy⟩ := pauli_pairing_represents_functional f
      refine ⟨y, fun i => ?_⟩
      have he := LinearMap.congr_fun hf (basis i)
      change f (a i) = basis.coord j (basis i) at he
      rw [hy, he, Module.Basis.coord_apply, Module.Basis.repr_self]
      simp [Finsupp.single_apply]
    choose dual hDual using hProbe
    have hRank := pauli_fixed_space_dimension a dual hComm (fun i j => hDual j i)
    rw [Fintype.card_coe, show T.card = 132 + 2 * k.val from hCard,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hRank
    exact hRank

end DumerZinovievDistanceFive.StabilizerCodes
