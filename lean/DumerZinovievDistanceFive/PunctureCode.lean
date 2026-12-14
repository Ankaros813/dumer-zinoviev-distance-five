import Mathlib

/-! # The binary puncture code

This is a self-contained verification file. The prerequisite sections contain the
definitions and certificates used by the results in the final section.
-/

/-! ## Prerequisite: Hermitian puncturing -/

/-! Hermitian duality, coordinate projection and preservation of distance (Proposition 3.1). -/

namespace DumerZinovievDistanceFive.PunctureCode.Model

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

end DumerZinovievDistanceFive.PunctureCode.Model

/-! ## Prerequisite: the quaternary parent model -/

/-! The quaternary parent code, finite-field model, rank and distance (Section 2.1). -/

namespace DumerZinovievDistanceFive.PunctureCode.Model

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

end DumerZinovievDistanceFive.PunctureCode.Model

namespace DumerZinovievDistanceFive.PunctureCode

open DumerZinovievDistanceFive.PunctureCode.Model Polynomial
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

end DumerZinovievDistanceFive.PunctureCode

/-! ## Theme results: PunctureCode -/

/-! Binary parity checks, cyclic generator and defining zeros, BCH bounds and the constraint rank (Sections 2.2 and 2.3). -/

namespace DumerZinovievDistanceFive.PunctureCode.Model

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

end DumerZinovievDistanceFive.PunctureCode.Model

namespace DumerZinovievDistanceFive.PunctureCode

open DumerZinovievDistanceFive.PunctureCode.Model Polynomial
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

set_option maxHeartbeats 700000 in
/-- The Rains puncture code is the binary Euclidean dual of the span of
coordinate norm vectors, as in Section 2.2. -/
theorem puncture_norm_span :
    binaryPunctureCode = binaryEuclideanDual
      (Submodule.span (ZMod 2)
        (Set.range (fun x : parentCode => fun j => (x.val j ^ 3).re))) := by
  ext u
  let T := binarySupport u
  let dot := dotProductEquiv (ZMod 2) (Fin 341) u
  have hNorm (x : Fin 341 → F4) :
      hermitian conjugate (restrict T x) (restrict T x) = 0 ↔
        (∑ j, u j * (x j ^ 3).re) = 0 := by
    let R : F4 →ₗ[ZMod 2] ZMod 2 := QuadraticAlgebra.reₗ 1 1
    let I : F4 →ₗ[ZMod 2] ZMod 2 := QuadraticAlgebra.imₗ 1 1
    have hSymbol : ∀ a : F4,
        (a * conjugate a).re = (a ^ 3).re ∧ (a * conjugate a).im = 0 := by decide
    have hBit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hRe : R (hermitian conjugate (restrict T x) (restrict T x)) =
        ∑ j, u j * (x j ^ 3).re := by
      change R (∑ j : T, x j * conjugate (x j)) = _
      rw [map_sum, Finset.univ_eq_attach, Finset.sum_attach T (fun j => R (x j * conjugate (x j)))]
      have hSum : (∑ j ∈ T, u j * (x j ^ 3).re) = ∑ j, u j * (x j ^ 3).re := by
        apply Finset.sum_subset (subset_univ _)
        intro j _ hj
        have h0 : u j = 0 := by simpa [T, binarySupport] using hj
        rw [h0, zero_mul]
      rw [← hSum]
      apply Finset.sum_congr rfl
      intro j hj
      have h1 : u j = 1 := hBit _ (mem_filter.mp hj).2
      rw [h1, one_mul]
      exact (hSymbol (x j)).1
    have hIm : I (hermitian conjugate (restrict T x) (restrict T x)) = 0 := by
      change I (∑ j : T, x j * conjugate (x j)) = _
      rw [map_sum]
      exact Finset.sum_eq_zero (fun j _ => (hSymbol (x j)).2)
    constructor
    · intro h
      rw [h, map_zero] at hRe
      exact hRe.symm
    · intro h
      rw [h] at hRe
      exact QuadraticAlgebra.ext hRe hIm
  have hDot :
      u ∈ binaryEuclideanDual (Submodule.span (ZMod 2)
          (Set.range (fun x : parentCode => fun j => (x.val j ^ 3).re))) ↔
        ∀ x ∈ parentCode, (∑ j, u j * (x j ^ 3).re) = 0 := by
    change dot ∈ (Submodule.span (ZMod 2) (Set.range (fun x : parentCode =>
      fun j => (x.val j ^ 3).re))).dualAnnihilator ↔ _
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h x hx
      let b : Fin 341 → ZMod 2 := fun j => (x j ^ 3).re
      have hb : b ∈ Set.range (fun a : parentCode => fun j => (a.val j ^ 3).re) :=
        ⟨⟨x, hx⟩, rfl⟩
      have hz := h b (Submodule.subset_span hb)
      change (∑ j, u j * (x j ^ 3).re) = 0 at hz
      exact hz
    · intro h
      have hk : Submodule.span (ZMod 2) (Set.range (fun x : parentCode =>
          fun j => (x.val j ^ 3).re)) ≤ dot.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨x, rfl⟩
        exact LinearMap.mem_ker.mpr (h x.val x.property)
      exact fun x hx => LinearMap.mem_ker.mp (hk hx)
  rw [hDot, binary_mem_iff_admissible, parent_projection_self_orthogonal]
  constructor
  · intro h x hx
    exact (hNorm x).mp (h x hx x hx)
  · intro h x hx y hy
    let B := fun x y : Fin 341 → F4 => hermitian conjugate (restrict T x) (restrict T y)
    have hDiag (a : Fin 341 → F4) (ha : a ∈ parentCode) : B a a = 0 :=
      (hNorm a).mpr (h a ha)
    have hAdd₁ (a b c : Fin 341 → F4) : B (a + b) c = B a c + B b c := by
      simp [B, hermitian, restrict, add_mul, Finset.sum_add_distrib]
    have hAdd₂ (a b c : Fin 341 → F4) : B a (b + c) = B a b + B a c := by
      simp [B, hermitian, restrict, mul_add, Finset.sum_add_distrib]
    have hMul₁ (a b : Fin 341 → F4) :
        B (omega4 • a) b = omega4 * B a b := by
      simp [B, hermitian, restrict, Finset.mul_sum, mul_assoc]
    have hMul₂ (a b : Fin 341 → F4) :
        B a (omega4 • b) = conjugate omega4 * B a b := by
      simp [B, hermitian, restrict, Finset.mul_sum, mul_left_comm]
    have h₁ := hDiag (x + y) (parentCode.add_mem hx hy)
    rw [hAdd₁, hAdd₂, hAdd₂, hDiag x hx, hDiag y hy, zero_add, add_zero] at h₁
    have hxω := parentCode.smul_mem omega4 hx
    have h₂ := hDiag (omega4 • x + y) (parentCode.add_mem hxω hy)
    rw [hAdd₁, hAdd₂, hAdd₂, hDiag (omega4 • x) hxω, hDiag y hy,
      zero_add, add_zero, hMul₁, hMul₂] at h₂
    exact (by decide : ∀ a b : F4, a + b = 0 →
      omega4 * a + conjugate omega4 * b = 0 → a = 0) _ _ h₁ h₂

/-- The nine binary cyclotomic cosets and their sizes in Proposition 2.1. -/
theorem defining_zero_cosets :
    let representatives : Fin 9 → ℕ := ![0, 1, 3, 5, 11, 21, 85, 149, 165]
    let sizes : Fin 9 → ℕ := ![1, 10, 10, 10, 5, 10, 10, 10, 5]
    let orbit := fun s => (Finset.range 10).image (fun i => (2 ^ i * s) % 341)
    (∀ i, (orbit (representatives i)).card = sizes i) ∧
    (Finset.univ.biUnion (orbit ∘ representatives)) = definingZeros := by
  native_decide

/-- Interpret a binary word as a polynomial, with coordinate zero the constant term. -/
noncomputable def punctureWordPolynomial : (Fin 341 → ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun u := ∑ j : Fin 341, monomial j.val (u j)
  map_add' u v := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- The polynomial with the coefficients of the hexadecimal generator in (5). -/
noncomputable def punctureGeneratorPolynomial : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 72, monomial i (if generator.testBit i then 1 else 0)

set_option maxHeartbeats 950000 in
/-- Polynomial divisibility and the degree-270 message representation of the puncture code. -/
theorem puncture_polynomial :
    let G := punctureGeneratorPolynomial
    G.Monic ∧ G.natDegree = 71 ∧
      ∀ u : Fin 341 → ZMod 2,
        (u ∈ binaryPunctureCode ↔ G ∣ punctureWordPolynomial u) ∧
        (u ∈ binaryPunctureCode ↔
          ∃ Q : (ZMod 2)[X], Q.natDegree < 270 ∧ punctureWordPolynomial u = G * Q) := by
  let G := punctureGeneratorPolynomial
  obtain ⟨_, _, _, hTop, hBits, _⟩ := cyclic_puncture_certificate
  have hHigh (i : ℕ) (hi : 72 ≤ i) : generator.testBit i = false :=
    Nat.testBit_eq_false_of_lt (hBits.trans_le (Nat.pow_le_pow_right (by decide) hi))
  have hG (i : ℕ) : G.coeff i = if generator.testBit i then 1 else 0 := by
    change (∑ j ∈ range 72, monomial j (if generator.testBit j then (1 : ZMod 2) else 0)).coeff i = _
    rw [finset_sum_coeff]
    by_cases hi : i < 72
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [coeff_monomial, hj]
      · exact fun hc => (hc (mem_range.mpr hi)).elim
    · simp only [hHigh i (by omega), Bool.false_eq_true, if_false]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := mem_range.mp hj
      simp [coeff_monomial, show j ≠ i by omega]
  have hGTop : G.coeff 71 = 1 := by simp [hG, hTop]
  have hDegree : G.natDegree = 71 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hGTop ▸ one_ne_zero)
    exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hG, hHigh i (by omega)]
  have hMonic : G.Monic := by rw [Monic, ← coeff_natDegree, hDegree, hGTop]
  have hU (u : Fin 341 → ZMod 2) (i : ℕ) :
      (punctureWordPolynomial u).coeff i = if hi : i < 341 then u ⟨i, hi⟩ else 0 := by
    change (∑ j : Fin 341, monomial j.val (u j)).coeff i = _
    rw [finset_sum_coeff]
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin 341)]
      · simp
      · intro j _ hj
        simp [coeff_monomial, show j.val ≠ i from fun h => hj (Fin.ext h)]
      · simp
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hj := j.isLt
      simp [coeff_monomial, show j.val ≠ i by omega]
  have hInj : Function.Injective punctureWordPolynomial := by
    intro u v h
    funext j
    simpa only [hU, dif_pos j.isLt, Fin.eta] using congrArg (fun p : (ZMod 2)[X] => p.coeff j.val) h
  have hShift (k : Fin 270) : punctureWordPolynomial (generatorWord k) = G * X ^ k.val := by
    ext i
    rw [hU, coeff_mul_X_pow']
    by_cases hi : i < 341
    · simp [hi, generatorWord, Nat.testBit_shiftLeft, hG]
      split <;> simp_all
    · rw [dif_neg hi]
      split_ifs with hk
      · have h : 72 ≤ i - k.val := by have := k.isLt; omega
        simp [hG, hHigh _ h]
      · rfl
  have hCombine (c : Fin 270 → ZMod 2) :
      punctureWordPolynomial (∑ k : Fin 270, c k • generatorWord k) =
        G * (∑ k : Fin 270, monomial k.val (c k)) := by
    simp only [map_sum, map_smul, hShift, ← C_mul_X_pow_eq_monomial,
      Finset.mul_sum, smul_eq_C_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hMonic, hDegree, fun u => ?_⟩
  have hForward (hu : u ∈ binaryPunctureCode) : G ∣ punctureWordPolynomial u := by
    rw [puncture_generator_span] at hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hu
    exact ⟨_, (congrArg punctureWordPolynomial hc).symm.trans (hCombine c)⟩
  have hBounded (h : G ∣ punctureWordPolynomial u) :
      ∃ Q : (ZMod 2)[X], Q.natDegree < 270 ∧ punctureWordPolynomial u = G * Q := by
    obtain ⟨Q, hQ⟩ := h
    refine ⟨Q, ?_, hQ⟩
    by_cases hzero : Q = 0
    · simp [hzero]
    · have hUdeg : (punctureWordPolynomial u).natDegree ≤ 340 :=
        natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [hU, dif_neg (by omega)]
      rw [hQ, natDegree_mul hMonic.ne_zero hzero, hDegree] at hUdeg
      omega
  have hBackward (h : ∃ Q : (ZMod 2)[X], Q.natDegree < 270 ∧
      punctureWordPolynomial u = G * Q) : u ∈ binaryPunctureCode := by
    obtain ⟨Q, hQ, hEq⟩ := h
    have hExpand : (∑ k : Fin 270, monomial k.val (Q.coeff k.val)) = Q := by
      rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (Q.coeff i))]
      simpa only [C_mul_X_pow_eq_monomial] using (Q.as_sum_range_C_mul_X_pow' hQ).symm
    rw [puncture_generator_span]
    apply (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mpr
    refine ⟨fun k => Q.coeff k.val, hInj ?_⟩
    rw [hCombine, hExpand, hEq]
  exact ⟨⟨hForward, fun h => hBackward (hBounded h)⟩,
    ⟨fun h => hBounded (hForward h), hBackward⟩⟩

set_option maxHeartbeats 950000 in
/-- The defining-root characterization of Proposition 2.1 in the extension of (1). -/
theorem puncture_defining_roots (u : Fin 341 → ZMod 2) :
    let f : F4[X] := X ^ 5 + X ^ 2 + 1
    let z := AdjoinRoot.root f
    let ξ := (z + z ^ 2 + AdjoinRoot.of f omega4) ^ 3
    let embed := (AdjoinRoot.of f).comp (algebraMap (ZMod 2) F4)
    let G := punctureGeneratorPolynomial
    let U := punctureWordPolynomial u
    orderOf ξ = 341 ∧
    G.map embed = ∏ s ∈ definingZeros, (X - C (ξ ^ s)) ∧
    (∀ s : Fin 341, G.eval₂ embed (ξ ^ s.val) = 0 ↔ s.val ∈ definingZeros) ∧
    (u ∈ binaryPunctureCode ↔ ∀ s ∈ definingZeros, U.eval₂ embed (ξ ^ s) = 0) := by
  classical
  let f : F4[X] := X ^ 5 + X ^ 2 + 1
  let z := AdjoinRoot.root f
  let γ := z + z ^ 2 + AdjoinRoot.of f omega4
  let ξ := γ ^ 3
  letI : Fact (Irreducible f) := ⟨extension_irreducible⟩
  let embed := (AdjoinRoot.of f).comp (algebraMap (ZMod 2) F4)
  let G := punctureGeneratorPolynomial
  let U := punctureWordPolynomial u
  obtain ⟨hOrder, coordinates, _, hTable⟩ := parent_power_table
  have hγ : orderOf γ = 1023 := hOrder
  have hξ : orderOf ξ = 341 := by
    change orderOf (γ ^ 3) = _
    rw [orderOf_pow_of_dvd (by decide) (by rw [hγ]; decide), hγ]
  have hBounds : ∀ s ∈ definingZeros, s < 341 := by
    intro s hs
    obtain ⟨p, _, rfl⟩ := mem_image.mp hs
    have := Nat.mod_lt (p.1 + 2 * p.2) (by decide : 0 < 1023)
    omega
  obtain ⟨_, hCount, _, _, _, _, _, hZeros, _⟩ := cyclic_puncture_certificate
  have hEval (s : ℕ) :
      G.eval₂ embed (ξ ^ s) = coordinates
        (∑ i ∈ (range 72).filter (fun i => generator.testBit i), gammaPowers[(3 * s * i) % 1023]!) := by
    simp only [G, punctureGeneratorPolynomial, eval₂_finset_sum, eval₂_monomial, map_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : generator.testBit i = true
    · simp only [hi, if_true, map_one, one_mul]
      let k : Fin 1023 := ⟨(3 * s * i) % 1023, Nat.mod_lt _ (by decide)⟩
      have hk : coordinates gammaPowers[(3 * s * i) % 1023]! = γ ^ ((3 * s * i) % 1023) :=
        hTable k
      rw [hk]
      have hmod := pow_mod_orderOf γ (3 * s * i)
      rw [hγ] at hmod
      simpa only [ξ, ← pow_mul] using hmod.symm
    · simp [hi]
  have hRoot (s : ℕ) (hs : s < 341) : G.eval₂ embed (ξ ^ s) = 0 ↔ s ∈ definingZeros := by
    rw [hEval, ← map_zero coordinates, coordinates.injective.eq_iff]
    have hEq : (∑ i ∈ (range 72).filter (fun i => generator.testBit i),
        gammaPowers[(3 * s * i) % 1023]!) = 0 ↔ ∀ j, evalGenerator s j = 0 := by
      constructor
      · intro h j
        simpa only [Finset.sum_apply, Pi.zero_apply, evalGenerator] using congrFun h j
      · intro h
        funext j
        simpa only [Finset.sum_apply, Pi.zero_apply, evalGenerator] using h j
    exact hEq.trans (hZeros ⟨s, hs⟩)
  let S := definingZeros.attach
  let factor (s : ↥definingZeros) : (AdjoinRoot f)[X] := X - C (ξ ^ s.val)
  have hInj : Function.Injective (fun s : ↥definingZeros => ξ ^ s.val) := by
    intro s t he
    apply Subtype.ext
    apply pow_injOn_Iio_orderOf (x := ξ) _ _ he
    · simpa only [Set.mem_Iio, hξ] using hBounds s.val s.property
    · simpa only [Set.mem_Iio, hξ] using hBounds t.val t.property
  have hCoprime (s : ↥definingZeros) (_ : s ∈ S) (t : ↥definingZeros) (_ : t ∈ S)
      (hst : s ≠ t) : IsCoprime (factor s) (factor t) :=
    pairwise_coprime_X_sub_C hInj hst
  have hFact (p : (AdjoinRoot f)[X]) : (∏ s ∈ S, factor s) ∣ p ↔
      ∀ s ∈ definingZeros, p.eval (ξ ^ s) = 0 := by
    constructor
    · intro h s hs
      have hd : factor ⟨s, hs⟩ ∣ ∏ t ∈ S, factor t :=
        Finset.dvd_prod_of_mem factor (mem_attach _ _)
      exact dvd_iff_isRoot.mp (hd.trans h)
    · intro h
      apply Finset.prod_dvd_of_coprime hCoprime
      intro s _
      exact dvd_iff_isRoot.mpr (h s.val s.property)
  obtain ⟨hMonic, hDegree, hMembership⟩ := puncture_polynomial
  have hFactorization : G.map embed = ∏ s ∈ S, factor s := by
    apply eq_of_monic_of_dvd_of_natDegree_le
    · exact monic_prod_X_sub_C _ _
    · exact hMonic.map _
    · apply (hFact _).mpr
      intro s hs
      rw [eval_map]
      exact (hRoot s (hBounds s hs)).mpr hs
    · rw [natDegree_map_eq_of_injective embed.injective, hDegree, natDegree_prod_of_monic]
      · simp only [factor, natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          S, Finset.card_attach, hCount, le_refl]
      · intro s _
        exact monic_X_sub_C _
  refine ⟨hξ, ?_, fun s => hRoot s.val s.isLt, ?_⟩
  · rw [← Finset.prod_attach definingZeros (fun s => X - C (ξ ^ s))]
    exact hFactorization
  · rw [(hMembership u).1, ← map_dvd_map embed embed.injective hMonic, hFactorization, hFact]
    change (∀ s ∈ definingZeros, (U.map embed).eval (ξ ^ s) = 0) ↔
      ∀ s ∈ definingZeros, U.eval₂ embed (ξ ^ s) = 0
    simp only [eval_map]

end DumerZinovievDistanceFive.PunctureCode
