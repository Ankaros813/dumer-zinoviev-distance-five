import Mathlib

/-! # The Dumer–Zinoviev parent code

This is a self-contained verification file. The prerequisite sections contain the
definitions and certificates used by the results in the final section.
-/

/-! ## Prerequisite: Hermitian puncturing -/

/-! Hermitian duality, coordinate projection and preservation of distance (Proposition 3.1). -/

namespace DumerZinovievDistanceFive.ParentCode.Model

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

end DumerZinovievDistanceFive.ParentCode.Model

/-! ## Theme results: ParentCode -/

/-! The quaternary parent code, finite-field model, rank and distance (Section 2.1). -/

namespace DumerZinovievDistanceFive.ParentCode.Model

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

end DumerZinovievDistanceFive.ParentCode.Model

namespace DumerZinovievDistanceFive.ParentCode

open DumerZinovievDistanceFive.ParentCode.Model Polynomial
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

end DumerZinovievDistanceFive.ParentCode
