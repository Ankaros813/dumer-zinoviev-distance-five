import Mathlib

/-! # Explicit distance-five constructions

This is a self-contained verification file. The prerequisite sections contain the
definitions and certificates used by the results in the final section.
-/

/-! ## Prerequisite: Hermitian puncturing -/

/-! Hermitian duality, coordinate projection and preservation of distance (Proposition 3.1). -/

namespace DumerZinovievDistanceFive.ExplicitConstruction.Model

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

end DumerZinovievDistanceFive.ExplicitConstruction.Model

/-! ## Prerequisite: the quaternary parent -/

/-! The quaternary parent code, finite-field model, rank and distance (Section 2.1). -/

namespace DumerZinovievDistanceFive.ExplicitConstruction.Model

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

end DumerZinovievDistanceFive.ExplicitConstruction.Model

namespace DumerZinovievDistanceFive.ExplicitConstruction

open DumerZinovievDistanceFive.ExplicitConstruction.Model Polynomial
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

end DumerZinovievDistanceFive.ExplicitConstruction

/-! ## Prerequisite: binary membership and self-orthogonality -/

/-! Binary parity checks, cyclic generator and defining zeros, BCH bounds and the constraint rank (Sections 2.2 and 2.3). -/

namespace DumerZinovievDistanceFive.ExplicitConstruction.Model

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

end CyclicPuncture

end DumerZinovievDistanceFive.ExplicitConstruction.Model

namespace DumerZinovievDistanceFive.ExplicitConstruction

open DumerZinovievDistanceFive.ExplicitConstruction.Model Polynomial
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

end DumerZinovievDistanceFive.ExplicitConstruction

/-! ## Theme results: ExplicitConstruction -/

/-! All Table 8 masks, the common logical witness, and the worked example (Proposition 3.2 and Appendix A). -/

namespace DumerZinovievDistanceFive.ExplicitConstruction.Model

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

end DumerZinovievDistanceFive.ExplicitConstruction.Model

namespace DumerZinovievDistanceFive.ExplicitConstruction

open DumerZinovievDistanceFive.ExplicitConstruction.Model Polynomial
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

/-- Appendix A's first eight columns for length 244. -/
theorem appendix_reconstruction :
    let m := appendixMask (56 : Fin 99)
    let T := retained m
    let coordinates := T.sort (· ≤ ·)
    let ω := omega4
    let displayed : Fin 10 → Fin 8 → F4 :=
      ![![1,ω,ω^2,ω^2,1,ω^2,0,ω^2],
        ![0,1,0,0,ω,1,0,ω^2],
        ![0,1,1,1,1,1,1,0],
        ![0,0,0,1,ω,0,1,ω^2],
        ![0,0,1,1,ω,1,ω^2,1],
        ![1,0,ω,1,1,0,0,ω^2],
        ![0,ω,0,ω^2,1,1,ω^2,ω^2],
        ![0,ω,1,ω,1,ω^2,ω,0],
        ![0,0,ω,1,ω,0,ω,1],
        ![0,ω^2,ω^2,1,1,ω^2,1,0]]
    m = 0x1517ffeefefffffffe9fad5c9ff6fd3fb77ef3ed7f4bf6dfde369fffe6f7677bf7f74afe62a287d1487337 ∧
    m % 4096 = 0x337 ∧ coordinates.take 8 = [0, 1, 2, 4, 5, 8, 9, 12] ∧
    (∀ i : Fin 10, ∀ q : Fin 8, parentH i coordinates[q.val]! = displayed i q) := by
  native_decide

/-- The logical operator of (6) in the column order used for the worked example. -/
theorem appendix_logical_positions :
    let columns := (retained (appendixMask (56 : Fin 99))).sort (· ≤ ·)
    ∀ i : Fin 244, commonWitness columns[i.val]! =
      if i = 0 then 1
      else if i = 31 ∨ i = 54 ∨ i = 77 then omega4 ^ 2
      else if i = 122 then omega4 else 0 := by
  native_decide

end DumerZinovievDistanceFive.ExplicitConstruction
