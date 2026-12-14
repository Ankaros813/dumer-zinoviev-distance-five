import Mathlib

/-! # Maximum puncture weight

This is a self-contained verification file. The prerequisite sections contain the
definitions and certificates used by the results in the final section.
-/

/-! ## Prerequisite: Hermitian puncturing -/

/-! Hermitian duality, coordinate projection and preservation of distance (Proposition 3.1). -/

namespace DumerZinovievDistanceFive.MaximumPunctureWeight.Model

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

end DumerZinovievDistanceFive.MaximumPunctureWeight.Model

/-! ## Prerequisite: the quaternary parent model -/

/-! The quaternary parent code, finite-field model, rank and distance (Section 2.1). -/

namespace DumerZinovievDistanceFive.MaximumPunctureWeight.Model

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

end DumerZinovievDistanceFive.MaximumPunctureWeight.Model

namespace DumerZinovievDistanceFive.MaximumPunctureWeight

open DumerZinovievDistanceFive.MaximumPunctureWeight.Model Polynomial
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

end DumerZinovievDistanceFive.MaximumPunctureWeight

/-! ## Prerequisite: binary membership and self-orthogonality -/

/-! Binary parity checks, cyclic generator and defining zeros, BCH bounds and the constraint rank (Sections 2.2 and 2.3). -/

namespace DumerZinovievDistanceFive.MaximumPunctureWeight.Model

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

end DumerZinovievDistanceFive.MaximumPunctureWeight.Model

namespace DumerZinovievDistanceFive.MaximumPunctureWeight

open DumerZinovievDistanceFive.MaximumPunctureWeight.Model Polynomial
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

end DumerZinovievDistanceFive.MaximumPunctureWeight

/-! ## Prerequisite: Table 8 masks -/

/-! All Table 8 masks, the common logical witness, and the worked example (Proposition 3.2 and Appendix A). -/

namespace DumerZinovievDistanceFive.MaximumPunctureWeight.Model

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

end DumerZinovievDistanceFive.MaximumPunctureWeight.Model

/-! ## Theme results: MaximumPunctureWeight -/

/-! The maximum-weight proof and the finite clique certificates (Theorem 4.1 and Appendix B). -/

namespace DumerZinovievDistanceFive.MaximumPunctureWeight.Model

open scoped BigOperators
open Finset

set_option autoImplicit false
set_option maxRecDepth 1800

section MaximumLength

open Matrix

def parentAdjoint : Matrix (Fin 341) (Fin 10) F4 :=
  fun j i => conjugate (parentH i j)

/-- Inverse of the Gram matrix of the full parent. -/
def gramInverse : Matrix (Fin 10) (Fin 10) F4 :=
  !![0,0,0,0,0,1,0,0,1,0;
     0,0,0,0,0,0,1,0,1,1;
     0,0,0,0,0,0,1,1,0,0;
     0,0,0,0,0,1,0,0,1,1;
     0,0,0,0,0,0,1,1,1,1;
     1,0,0,1,0,0,0,0,0,0;
     0,1,1,0,1,0,0,0,0,0;
     0,0,1,0,1,0,0,0,0,0;
     1,1,0,1,1,0,0,0,0,0;
     0,1,0,1,1,0,0,0,0,0]

def kernelTable : Array (Array F4) :=
  Array.ofFn fun i : Fin 341 =>
    let row := Array.ofFn fun b : Fin 10 => (parentAdjoint * gramInverse) i b
    Array.ofFn fun j : Fin 341 => ∑ b : Fin 10, row[b.val] * parentH b j

def kernelAt (i j : Fin 341) : F4 :=
  let row := kernelTable[i.val]'(by simp [kernelTable])
  row[j.val]'(by simp [row, kernelTable, Array.getElem_ofFn])

def shiftScale (i : Fin 341) : F4 :=
  if i = 340 then omega4 ^ 2 else 1

def parityPairs : Finset (Fin 10 × Fin 10) :=
  {(0,1), (0,5), (0,7), (0,9), (1,0), (1,1), (1,2), (1,3), (1,6), (1,7),
   (1,9), (2,0), (2,7), (2,8), (3,0), (3,1), (3,2), (3,9), (4,4)}

/-- Finite identities used in the rank and cyclic-shift proof of Theorem 4.1. -/
theorem gram_certificate :
    (∀ a b, (((parentH : Matrix (Fin 10) (Fin 341) F4) * parentAdjoint) * gramInverse) a b =
      (1 : Matrix (Fin 10) (Fin 10) F4) a b) ∧
    (∀ i, kernelAt i i = 0) ∧
    (∀ i, conjugate (shiftScale i) * shiftScale i = 1) ∧
    (∀ i j, kernelAt (i + 1) (j + 1) =
      conjugate (shiftScale i) * kernelAt i j * shiftScale j) ∧
    (∀ j : Fin 341, (∑ ab ∈ parityPairs,
      parentH ab.1 j * conjugate (parentH ab.2 j)) = 1) := by
  native_decide

def graphVertices : List (Fin 341) :=
  (List.finRange 341).filter fun i => i != 0 && kernelAt 0 i != 0

def graphNeighbors (i j : Fin 341) : Bool :=
  decide (i < j ∧ kernelAt i j = kernelAt i 0 * kernelAt 0 j)

def graphTable : Array (Array Bool) :=
  Array.ofFn fun i : Fin 341 => Array.ofFn fun j : Fin 341 => graphNeighbors i j

def graphEdge (i j : Fin 341) : Bool :=
  let row := graphTable[i.val]'(by simp [graphTable])
  row[j.val]'(by simp [row, graphTable, Array.getElem_ofFn])

def countStarts {α : Type} (f : α → List α → ℕ) : List α → ℕ
  | [] => 0
  | i :: rest => f i rest + countStarts f rest

def cliqueCount {α : Type} (edge : α → α → Bool) : ℕ → List α → ℕ
  | 0, _ => 1
  | k + 1, candidates =>
    countStarts (fun i rest => cliqueCount edge k (rest.filter (edge i))) candidates

/-- The graph of Theorem 4.1, computed using the parent matrix over GF(4). -/
theorem compatibility_graph :
    (List.range 7).map (fun k => cliqueCount graphEdge (k + 1) graphVertices) =
      [270, 9765, 62800, 82970, 23340, 2170, 0] ∧
    ∀ s : List (Fin 341), s.Sublist graphVertices → s.length = 7 →
      ¬ s.Pairwise (fun i j => graphEdge i j = true) := by
  have hCounts : (List.range 7).map (fun k =>
      cliqueCount graphEdge (k + 1) graphVertices) = [270, 9765, 62800, 82970, 23340, 2170, 0] := by
    native_decide
  have hNone : cliqueCount graphEdge 7 graphVertices = 0 := by
    native_decide
  refine ⟨hCounts, ?_⟩
  have hfound (k : ℕ) (L s : List (Fin 341)) (hs : s.Sublist L) (hlen : s.length = k)
      (hp : s.Pairwise (fun i j => graphEdge i j = true)) : 0 < cliqueCount graphEdge k L := by
    induction k generalizing L s with
    | zero => simp [cliqueCount]
    | succ k ih =>
      induction L generalizing s with
      | nil =>
        have hz : s = [] := List.sublist_nil.mp hs
        simp [hz] at hlen
      | cons i rest ihRest =>
        obtain h | ⟨tail, rfl, hTail⟩ := List.sublist_cons_iff.mp hs
        · have hpos := ihRest s h hlen hp
          change 0 < cliqueCount graphEdge k (rest.filter (graphEdge i)) +
            cliqueCount graphEdge (k + 1) rest
          omega
        · obtain ⟨hEdges, hPair⟩ := List.pairwise_cons.mp hp
          have hKeep : tail.filter (graphEdge i) = tail :=
            List.filter_eq_self.mpr hEdges
          have hSub := hTail.filter (graphEdge i)
          rw [hKeep] at hSub
          have hpos := ih _ _ hSub (by simpa using hlen) hPair
          change 0 < cliqueCount graphEdge k (rest.filter (graphEdge i)) +
            cliqueCount graphEdge (k + 1) rest
          omega
  intro s hs hlen hp
  have := hfound 7 _ s hs hlen hp
  omega

set_option maxHeartbeats 2000000 in
/-- Theorem 4.1. The maximum admissible retained length for the parent in
equation (1) is 328. -/
theorem maximum_retained_length :
    (∃ T, IsAdmissible T ∧ T.card = 328) ∧
    ∀ T, IsAdmissible T → T.card ≤ 328 := by
  obtain ⟨hInv, hDiag, hNorm, hShift, hParity⟩ := gram_certificate
  constructor
  · let k : Fin 99 := 98
    exact ⟨retained (appendixMask k), (appendix_mask_certificates k).2.2.2.1,
      (appendix_mask_certificates k).2.1⟩
  intro T hT
  classical
  let U := Tᶜ
  by_contra hBound
  have hEven : 2 ∣ T.card := by
    have hsum : (∑ j ∈ T, (1 : F4)) = 0 := by
      calc
        _ = ∑ j ∈ T, ∑ ab ∈ parityPairs, parentH ab.1 j * conjugate (parentH ab.2 j) :=
          Finset.sum_congr rfl (fun j _ => (hParity j).symm)
        _ = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun ab _ => hT ab.1 ab.2
    have hcast := congrArg QuadraticAlgebra.re hsum
    have hz : (T.card : ZMod 2) = 0 := by simpa using hcast
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hUCard : U.card ≤ 11 := by
    dsimp [U]
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let A : Matrix (Fin 10) U F4 := fun i j => parentH i j
  let Aadj : Matrix U (Fin 10) F4 := fun j l => parentAdjoint j l
  let B := Aadj * gramInverse
  have hFull : A * Aadj = (parentH : Matrix (Fin 10) (Fin 341) F4) * parentAdjoint := by
    apply Matrix.ext
    intro i j
    change (∑ k : U, parentH i k * conjugate (parentH j k)) =
      ∑ k : Fin 341, parentH i k * conjugate (parentH j k)
    rw [Finset.univ_eq_attach U,
      Finset.sum_attach U (fun k => parentH i k * conjugate (parentH j k)),
      ← Finset.sum_add_sum_compl T, hT i j, zero_add]
  have hAB : A * B = 1 := by
    change A * (Aadj * gramInverse) = 1
    rw [← Matrix.mul_assoc, hFull]
    apply Matrix.ext
    exact hInv
  have hRankOfRightInverse {α : Type} [Fintype α] (V : Matrix (Fin 10) α F4)
      (Q : Matrix α (Fin 10) F4) (hVQ : V * Q = 1) : V.rank = 10 := by
    have h := Matrix.rank_mul_le_left V Q
    rw [hVQ, Matrix.rank_one, Fintype.card_fin] at h
    have hu := Matrix.rank_le_card_height (m := Fin 10) (n := α) (R := F4) V
    rw [Fintype.card_fin] at hu
    exact Nat.le_antisymm hu h
  have hRankA : A.rank = 10 := hRankOfRightInverse A B hAB
  let R : Matrix U U F4 := 1 - B * A
  have hAR : A * R = 0 := by
    change A * (1 - B * A) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAB, Matrix.one_mul, sub_self]
  have hRankR : R.rank ≤ 1 := by
    have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAR
    rw [hRankA, Fintype.card_coe] at h
    omega
  have hNonempty : U.Nonempty := by
    have h := Matrix.rank_le_card_width A
    rw [hRankA, Fintype.card_coe] at h
    exact Finset.card_pos.mp (by omega)
  let a : U := ⟨hNonempty.choose, hNonempty.choose_spec⟩
  have hR (i j : U) : R i j =
      (if i = j then 1 else 0) - kernelAt i j := by
    simp only [R, Matrix.sub_apply, Matrix.one_apply, B, Aadj, A, Matrix.mul_apply,
      kernelAt, kernelTable, Array.getElem_ofFn]
  have hOne (i : U) : R i i = 1 := by rw [hR, if_pos rfl, hDiag, sub_zero]
  have hFactor (i j : U) : R i j = R i a * R a j := by
    let P := Submodule.span F4 (Set.range R.col)
    have hColumn : R.col a ≠ 0 := by
      intro h
      have hzero : R a a = 0 := congrFun h a
      rw [hOne] at hzero
      exact one_ne_zero hzero
    have hSpan : F4 ∙ R.col a = P := by
      apply Submodule.eq_of_le_of_finrank_le
      · apply Submodule.span_mono
        intro w hw
        obtain rfl := Set.mem_singleton_iff.mp hw
        exact ⟨a, rfl⟩
      · rw [finrank_span_singleton hColumn, ← Matrix.rank_eq_finrank_span_cols]
        exact hRankR
    have hMember : R.col j ∈ F4 ∙ R.col a := by
      rw [hSpan]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMember
    have hca : c = R a j := by
      have he := congrFun hc a
      simpa only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hOne, mul_one] using he
    have he := congrFun hc i
    rw [hca, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.col_apply,
      mul_comm] at he
    exact he.symm
  have hNeg (x : F4) : -x = x := by
    rcases x with ⟨u, v⟩
    exact (by decide : ∀ u v : ZMod 2, -(⟨u,v⟩ : F4) = ⟨u,v⟩) u v
  have hOff (i j : U) (hne : i ≠ j) : R i j = kernelAt i j := by
    rw [hR, if_neg hne, zero_sub, hNeg]
  have hBig : 8 ≤ U.card := by
    have h := Matrix.rank_le_card_width A
    rw [hRankA, Fintype.card_coe] at h
    omega
  have hVertex (j : U) (hj : j ≠ a) : kernelAt a j ≠ 0 := by
    have hf := hFactor j j
    rw [hOne, hOff j a hj, hOff a j (Ne.symm hj)] at hf
    intro hz
    rw [hz, mul_zero] at hf
    exact one_ne_zero hf
  have hEdge (i j : U) (hi : i ≠ a) (hj : j ≠ a) (hij : i ≠ j) :
      kernelAt i j = kernelAt i a * kernelAt a j := by
    simpa only [hOff i j hij, hOff i a hi, hOff a j (Ne.symm hj)] using hFactor i j
  have hCastSucc (d : ℕ) : Fin.ofNat 341 (d + 1) = Fin.ofNat 341 d + 1 := by
    apply Fin.ext
    change (d + 1) % 341 = (d % 341 + 1) % 341
    rw [Nat.mod_add_mod]
  have hTransport (d : ℕ) :
      (∀ j : U, j ≠ a → kernelAt (a.val + Fin.ofNat 341 d) (j.val + Fin.ofNat 341 d) ≠ 0) ∧
      (∀ i j : U, i ≠ a → j ≠ a → i ≠ j →
        kernelAt (i.val + Fin.ofNat 341 d) (j.val + Fin.ofNat 341 d) =
          kernelAt (i.val + Fin.ofNat 341 d) (a.val + Fin.ofNat 341 d) * kernelAt (a.val + Fin.ofNat 341 d) (j.val + Fin.ofNat 341 d)) := by
    induction d with
    | zero =>
      have h0 : Fin.ofNat 341 0 = 0 := rfl
      simpa only [h0, add_zero] using And.intro hVertex hEdge
    | succ d ih =>
      simp only [hCastSucc, ← add_assoc]
      constructor
      · intro j hj
        rw [hShift]
        have hUnit (i : Fin 341) : shiftScale i ≠ 0 ∧ conjugate (shiftScale i) ≠ 0 := by
          constructor <;> intro hz <;> have h := hNorm i <;> simp [hz] at h
        exact mul_ne_zero (mul_ne_zero (hUnit _).2 (ih.1 j hj)) (hUnit _).1
      · intro i j hi hj hij
        rw [hShift, hShift, hShift, ih.2 i j hi hj hij]
        symm
        calc
          _ = (conjugate (shiftScale (i.val + Fin.ofNat 341 d)) *
              (kernelAt (i.val + Fin.ofNat 341 d) (a.val + Fin.ofNat 341 d) * kernelAt (a.val + Fin.ofNat 341 d) (j.val + Fin.ofNat 341 d)) *
              shiftScale (j.val + Fin.ofNat 341 d)) *
              (conjugate (shiftScale (a.val + Fin.ofNat 341 d)) * shiftScale (a.val + Fin.ofNat 341 d)) := by ring
          _ = _ := by rw [hNorm, mul_one]
  let d : ℕ := 341 - a.val.val
  let e : Fin 341 ≃ Fin 341 := Equiv.addRight (Fin.ofNat 341 d)
  have he0 : e a.val = 0 := by
    apply Fin.ext
    change (a.val.val + d % 341) % 341 = 0
    rw [Nat.add_mod_mod]
    have ha : a.val.val < 341 := a.val.isLt
    have : a.val.val + d = 341 := by dsimp [d]; omega
    rw [this, Nat.mod_self]
  let W := (U.erase a.val).map e.toEmbedding
  have hW : 7 ≤ W.card := by
    rw [Finset.card_map, Finset.card_erase_of_mem a.property]
    omega
  have hwitness (w : Fin 341) (hw : w ∈ W) :
      ∃ j : U, j ≠ a ∧ e j.val = w := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨⟨j, (Finset.mem_erase.mp hj).2⟩,
      fun heq => (Finset.mem_erase.mp hj).1 (congrArg Subtype.val heq), rfl⟩
  have hWVertex (w : Fin 341) (hw : w ∈ W) : w ∈ graphVertices := by
    obtain ⟨j, hj, he⟩ := hwitness w hw
    have h := (hTransport d).1 j hj
    change kernelAt (e a.val) (e j.val) ≠ 0 at h
    rw [he0, he] at h
    have hn : w ≠ 0 := fun hz => hj (Subtype.ext (e.injective (he.trans (hz.trans he0.symm))))
    apply List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨hn, h⟩
  have hWEdge (i j : Fin 341) (hi : i ∈ W) (hj : j ∈ W) (hij : i < j) :
      graphEdge i j = true := by
    obtain ⟨u, hu, hui⟩ := hwitness i hi
    obtain ⟨v, hv, hvj⟩ := hwitness j hj
    have h := (hTransport d).2 u v hu hv (fun h => hij.ne (hui.symm.trans (by rw [h, hvj])))
    change kernelAt (e u.val) (e v.val) =
      kernelAt (e u.val) (e a.val) * kernelAt (e a.val) (e v.val) at h
    simp only [graphEdge, graphTable, Array.getElem_ofFn, graphNeighbors, decide_eq_true_eq]
    exact ⟨hij, by rwa [hui, hvj, he0] at h⟩
  let ordered := W.sort (· ≤ ·)
  have hSorted : ordered.Pairwise (· < ·) := W.sortedLT_sort.pairwise
  have hEdges : ordered.Pairwise (fun i j => graphEdge i j = true) := by
    rw [List.pairwise_iff_getElem] at hSorted ⊢
    intro i j hi hj hij
    exact hWEdge _ _
      (Finset.mem_sort _ |>.mp (List.getElem_mem hi))
      (Finset.mem_sort _ |>.mp (List.getElem_mem hj)) (hSorted i j hi hj hij)
  have hSub : ordered.Sublist graphVertices := by
    have hFilt : graphVertices.filter (fun w => decide (w ∈ W)) = ordered := by
      apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
      · exact ((List.sortedLT_finRange 341).pairwise.filter _).filter _
      · exact hSorted
      · intro w
        simp only [List.mem_filter, decide_eq_true_eq, ordered, Finset.mem_sort]
        exact ⟨And.right, fun hw => ⟨hWVertex w hw, hw⟩⟩
    rw [← hFilt]
    exact List.filter_sublist
  have hLen : (ordered.take 7).length = 7 := by
    rw [List.length_take, Finset.length_sort, min_eq_left hW]
  exact compatibility_graph.2 _ ((List.take_sublist _ _).trans hSub) hLen
    (hEdges.sublist (List.take_sublist _ _))

end MaximumLength

/-- The defining polynomial relation for the primitive element used in Appendix B. -/
theorem appendix_B_power_relation :
    ∀ i : Fin 5,
      (∑ k ∈ ({0, 2, 3, 4, 8, 9, 10} : Finset ℕ), gammaPowers[k]! i) = 0 := by
  native_decide

end DumerZinovievDistanceFive.MaximumPunctureWeight.Model

namespace DumerZinovievDistanceFive.MaximumPunctureWeight

open DumerZinovievDistanceFive.MaximumPunctureWeight.Model Polynomial
open Finset hiding restrict
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500

/-- Multiply by `X` modulo the polynomial in the weight-330 calculation. -/
private def mulRoot (a : BitVec 10) : BitVec 10 :=
  (a <<< 1) ^^^ (if a.getLsbD 9 then 0x31d else 0)

private def binaryPowers : Array (BitVec 10) :=
  (List.iterate mulRoot 1 1023).toArray

/-- The table of `K(t)` from the appendix, using the polynomial remainder model. -/
private def appendixKernel : Array (BitVec 10) :=
  Array.ofFn fun t : Fin 341 => (exponentSet.sort (· ≤ ·)).foldl
    (fun a b => a ^^^ binaryPowers[(2 * b * t.val) % 1023]!) 0

private def multiplyRemainders (a b : BitVec 10) : BitVec 10 :=
  ((List.range 10).foldl (fun (s, p) j =>
    (if b.getLsbD j then s ^^^ p else s, mulRoot p)) (0, a)).1

/-- The polynomial-remainder construction of the appendix gives the same
vertices and oriented edges as the existing Gram certificate. -/
theorem appendix_graph :
    let K := fun (i : ℕ) => appendixKernel[i % 341]!
    ((List.finRange 341).filter fun i => i != 0 && K (341 - i.val) != 0) = graphVertices ∧
    (∀ i j : Fin 341,
      graphEdge i j = decide (i < j ∧
        K (i.val + 341 - j.val) = multiplyRemainders (K i.val) (K (341 - j.val)))) ∧
    (List.range 7).map (fun k => cliqueCount graphEdge (k + 1) graphVertices) =
      [270, 9765, 62800, 82970, 23340, 2170, 0] := by
  refine ⟨?_, ?_, compatibility_graph.1⟩
  · native_decide
  · native_decide

/-- Theorem 4.1 as a statement about words of the binary puncture code. -/
theorem maximum_puncture_weight :
    (∃ u ∈ binaryPunctureCode, weight u = 328) ∧
    ∀ u ∈ binaryPunctureCode, weight u ≤ 328 := by
  obtain ⟨⟨T, hT, hCard⟩, hUpper⟩ := maximum_retained_length
  constructor
  · let u : Fin 341 → ZMod 2 := fun j => if j ∈ T then 1 else 0
    have hu : binarySupport u = T := by
      ext j
      by_cases hj : j ∈ T <;> simp [binarySupport, u, hj]
    refine ⟨u, (binary_mem_iff_admissible u).mpr (hu ▸ hT), ?_⟩
    change (binarySupport u).card = 328
    rw [hu, hCard]
  · intro u hu
    exact hUpper (binarySupport u) ((binary_mem_iff_admissible u).mp hu)

/-- The even weights in the range discussed after Theorem 4.1. -/
theorem upper_weight_spectrum (w : Fin 42) :
    (∃ u ∈ binaryPunctureCode, weight u = 258 + 2 * w.val) ↔
      258 + 2 * w.val ≤ 328 := by
  constructor
  · rintro ⟨u, hu, hw⟩
    exact hw ▸ maximum_puncture_weight.2 u hu
  · intro hw
    let k : Fin 99 := ⟨63 + w.val, by omega⟩
    let m := appendixMask k
    let u : Fin 341 → ZMod 2 := fun j => if m.testBit j.val then 1 else 0
    obtain ⟨_, hCard, _, hGram, _⟩ := appendix_mask_certificates k
    have hSupport : binarySupport u = retained m := by
      ext j
      by_cases hj : m.testBit j.val = true <;> simp [binarySupport, retained, u, hj]
    have hu : u ∈ binaryPunctureCode := (binary_mem_iff_admissible u).mpr (hSupport.symm ▸ hGram)
    refine ⟨u, hu, ?_⟩
    change (binarySupport u).card = _
    rw [hSupport, hCard]
    dsimp [k]
    omega

/-- Nonzero coordinate multipliers preserve the admissible retained sets in Section 4. -/
theorem coordinate_scaling (T : Finset (Fin 341))
    (a : Fin 341 → F4) (ha : ∀ j, a j ≠ 0) :
    (∀ i l : Fin 10,
      (∑ j ∈ T, (a j * parentH i j) * conjugate (a j * parentH l j)) = 0) ↔
      IsAdmissible T := by
  have hNorm : ∀ c : F4, c ≠ 0 → c * conjugate c = 1 := by decide
  have hTerm (i l : Fin 10) (j : Fin 341) :
      (a j * parentH i j) * conjugate (a j * parentH l j) =
        parentH i j * conjugate (parentH l j) := by
    rw [map_mul]
    calc
      _ = (a j * conjugate (a j)) * (parentH i j * conjugate (parentH l j)) := by ring
      _ = _ := by rw [hNorm _ (ha j), one_mul]
  simp only [hTerm, IsAdmissible]

end DumerZinovievDistanceFive.MaximumPunctureWeight
