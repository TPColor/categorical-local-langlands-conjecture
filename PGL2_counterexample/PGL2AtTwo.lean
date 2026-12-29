import Mathlib.Algebra.CharP.Two
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Push

/-!
Selected algebraic steps in the PGL₂ counterexample to Fargues–Scholze I.10.2 at ℓ = 2.

The dual group is SL₂ in characteristic two. `V^(1)` is the Frobenius twist of the plane,
with basis `X 0 = x^2`, `X 1 = y^2`, so `Sym^m (V^(1))` = degree `m` forms in `X 0, X 1`.
We use the Hochschild cochain model for rational cohomology, with cochains given by
natural maps `SL_2(R)^n → M(R)`. The final categorical lemmas take the Ext bounds and
nonvanishing results as hypotheses.
-/

open MvPolynomial CategoryTheory

namespace PGL2AtTwo

universe u

abbrev SL2 (R : Type u) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R
abbrev Poly (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R

section Action
variable {R : Type u} [CommRing R]

/-- Action of `SL_2(R)` on `Sym(V^(1))`: `x^2 ↦ a^2 x^2 + c^2 y^2`, `y^2 ↦ b^2 x^2 + d^2 y^2`. -/
noncomputable def act (g : SL2 R) : Poly R →ₐ[R] Poly R :=
  aeval ![C (g.1 0 0 ^ 2) * X 0 + C (g.1 1 0 ^ 2) * X 1,
          C (g.1 0 1 ^ 2) * X 0 + C (g.1 1 1 ^ 2) * X 1]

/-- The class of `0 → V^(1) → Sym^2 V → k → 0`: `g(xy) - xy = ab x^2 + cd y^2`. -/
noncomputable def z (g : SL2 R) : Poly R :=
  C (g.1 0 0 * g.1 0 1) * X 0 + C (g.1 1 0 * g.1 1 1) * X 1

theorem act_X0 (g : SL2 R) :
    act g (X 0) = C (g.1 0 0) ^ 2 * X 0 + C (g.1 1 0) ^ 2 * X 1 := by simp [act]
theorem act_X1 (g : SL2 R) :
    act g (X 1) = C (g.1 0 1) ^ 2 * X 0 + C (g.1 1 1) ^ 2 * X 1 := by simp [act]
theorem act_C (g : SL2 R) (r : R) : act g (C r) = C r := by simp

theorem mul_entry (g h : SL2 R) (i j : Fin 2) :
    (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem act_mul (h2 : (2 : Poly R) = 0) (g h : SL2 R) (p : Poly R) :
    act (g * h) p = act g (act h p) := by
  have : act (g * h) = (act g).comp (act h) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, AlgHom.comp_apply, act_X0, map_add, map_mul, map_pow, act_C,
        act_X1, mul_entry]
      linear_combination (C (g.1 0 0) * C (h.1 0 0) * C (g.1 0 1) * C (h.1 1 0) * X 0
        + C (g.1 1 0) * C (h.1 0 0) * C (g.1 1 1) * C (h.1 1 0) * X 1) * h2
    · simp only [Fin.mk_one, AlgHom.comp_apply, act_X0, map_add, map_mul, map_pow, act_C,
        act_X1, mul_entry]
      linear_combination (C (g.1 0 0) * C (h.1 0 1) * C (g.1 0 1) * C (h.1 1 1) * X 0
        + C (g.1 1 0) * C (h.1 0 1) * C (g.1 1 1) * C (h.1 1 1) * X 1) * h2
  rw [this]; rfl

/-- `z` is a one-cocycle. -/
theorem z_mul (h2 : (2 : Poly R) = 0) (g h : SL2 R) : z (g * h) = z g + act g (z h) := by
  have hd : (C (h.1 0 0) * C (h.1 1 1) - C (h.1 0 1) * C (h.1 1 0) : Poly R) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← Matrix.det_fin_two, h.2, C_1]
  simp only [z, map_add, map_mul, act_C, act_X0, act_X1, mul_entry]
  linear_combination (C (g.1 0 0) * C (g.1 0 1) * X 0 + C (g.1 1 0) * C (g.1 1 1) * X 1) * hd
    + (C (g.1 0 0) * C (g.1 0 1) * C (h.1 0 1) * C (h.1 1 0) * X 0
      + C (g.1 1 0) * C (g.1 1 1) * C (h.1 0 1) * C (h.1 1 0) * X 1) * h2

theorem z_homog (g : SL2 R) : (z g).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))

theorem act_homog (g : SL2 R) {p : Poly R} {m : ℕ} (hp : p.IsHomogeneous m) :
    (act g p).IsHomogeneous m := by
  have := hp.aeval (![C (g.1 0 0 ^ 2) * X 0 + C (g.1 1 0 ^ 2) * X 1,
          C (g.1 0 1 ^ 2) * X 0 + C (g.1 1 1 ^ 2) * X 1] : Fin 2 → Poly R) (n := 1) (by
    intro i
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
    · exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))
  simpa [act] using this

/-- The Hochschild differential, with its usual signs. -/
noncomputable def dVal {n : ℕ} (f : (Fin n → SL2 R) → Poly R) (g : Fin (n + 1) → SL2 R) : Poly R :=
  act (g 0) (f fun i => g i.succ)
    + ∑ j : Fin (n + 1), (-1 : Poly R) ^ ((j : ℕ) + 1) * f (Fin.contractNth j (· * ·) g)

/-- The cup power `z^n`. -/
noncomputable def zCup : ∀ n : ℕ, (Fin n → SL2 R) → Poly R
  | 0, _ => 1
  | n + 1, g => z (g 0) * act (g 0) (zCup n fun i => g i.succ)

theorem sign (h2 : (2 : Poly R) = 0) (n : ℕ) : (-1 : Poly R) ^ n = 1 := by
  have : (-1 : Poly R) = 1 := by linear_combination -h2
  rw [this, one_pow]

theorem zCup_cocycle (h2 : (2 : Poly R) = 0) (n : ℕ) (g : Fin (n + 1) → SL2 R) :
    dVal (zCup n) g = 0 := by
  induction n with
  | zero => simp [dVal, zCup]
  | succ n ih =>
    have e0 : zCup (n + 1) (Fin.contractNth 0 (· * ·) g)
        = z (g 0 * g 1) * act (g 0 * g 1) (zCup n fun i => g i.succ.succ) := by
      simp only [zCup]
      congr 1
    have es (j : Fin (n + 1)) : zCup (n + 1) (Fin.contractNth j.succ (· * ·) g)
        = z (g 0) * act (g 0) (zCup n (Fin.contractNth j (· * ·) fun i => g i.succ)) := by
      have h0 : Fin.contractNth j.succ (· * ·) g 0 = g 0 := by simp [Fin.contractNth]
      have h1 : (fun i : Fin n => Fin.contractNth j.succ (· * ·) g i.succ)
          = Fin.contractNth j (· * ·) fun i => g i.succ := by
        funext i
        simp only [Fin.contractNth, Fin.val_succ, add_lt_add_iff_right, add_left_inj]
        rfl
      simp only [zCup, h0, h1]
    have := ih fun i => g i.succ
    simp only [dVal, sign h2, one_mul] at this ⊢
    rw [Fin.sum_univ_succ, e0]
    simp only [es]
    rw [← Finset.mul_sum, ← map_sum, z_mul h2, act_mul h2]
    have h3 : zCup (n + 1) (fun i => g i.succ)
        = z (g 1) * act (g 1) (zCup n fun i => g i.succ.succ) := rfl
    have h4 := congrArg (fun p => z (g 0) * act (g 0) p) this
    simp only [map_add, map_zero, mul_zero] at h4
    have h5 : (0 : Fin (n + 1)).succ = 1 := rfl
    rw [h5] at h4
    rw [h3, map_mul]
    linear_combination h4 + (act (g 0) (z (g 1))
      * act (g 0) (act (g 1) (zCup n fun i => g i.succ.succ))) * h2

end Action

section Cochains
variable (k : Type u) [Field k]

/-- Rational `n`-cochains of `SL_2` with values in `Sym^m(V^(1))`. -/
structure Cochain (n m : ℕ) where
  val : ∀ (R : Type u) [CommRing R] [Algebra k R], (Fin n → SL2 R) → Poly R
  homog : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Fin n → SL2 R),
    (val R g).IsHomogeneous m
  natural : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (g : Fin n → SL2 R),
    val S (fun i => Matrix.SpecialLinearGroup.map (φ : R →+* S) (g i))
      = MvPolynomial.map (φ : R →+* S) (val R g)

variable {k}

def Cochain.IsCocycle {n m : ℕ} (f : Cochain k n m) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Fin (n + 1) → SL2 R), dVal (f.val R) g = 0

def Cochain.IsCoboundary {n m : ℕ} (f : Cochain k (n + 1) m) : Prop :=
  ∃ h : Cochain k n m, ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Fin (n + 1) → SL2 R),
    dVal (h.val R) g = f.val R g

theorem map_act {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (g : SL2 R) (p : Poly R) :
    MvPolynomial.map φ (act g p)
      = act (Matrix.SpecialLinearGroup.map φ g) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i
    · simp [act_X0]
    · simp [act_X1]

variable (k) in
/-- `z^n` as a rational cochain with values in `Sym^n(V^(1))`. -/
noncomputable def zPow (n : ℕ) : Cochain k n n where
  val R _ _ g := zCup n g
  homog R _ _ g := by
    induction n with
    | zero => exact isHomogeneous_one _ _
    | succ n ih =>
      have := (z_homog (g 0)).mul (act_homog (g 0) (ih fun i => g i.succ))
      exact Eq.subst (motive := fun d =>
        (z (g 0) * act (g 0) (zCup n fun i => g i.succ)).IsHomogeneous d) (Nat.add_comm 1 n) this
  natural R S _ _ _ _ φ g := by
    induction n with
    | zero => simp [zCup]
    | succ n ih =>
      simp only [zCup, map_mul, map_act]
      rw [← ih fun i => g i.succ]
      congr 1
      simp [z]

/-! ### Square-zero test points -/

noncomputable def top (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

noncomputable def J (k : Type u) [Field k] (n : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin n) k) ^ 2)

theorem X_sq_mem (n : ℕ) (i : Fin n) : (X i : MvPolynomial (Fin n) k) ^ 2 ∈ J k n :=
  Ideal.subset_span ⟨i, rfl⟩

theorem top_J {n : ℕ} {p : MvPolynomial (Fin n) k} (hp : p ∈ J k n) : coeff (top n) p = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hp
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
  intro h
  have := h i
  simp [top] at this

theorem top_aeval {n : ℕ} (c : Fin n → MvPolynomial (Fin (n + 1)) k)
    (h1 : ∀ i, (c i).IsHomogeneous 1) (h2 : ∀ i, c i ^ 2 ∈ J k (n + 1))
    (p : MvPolynomial (Fin n) k) : coeff (top (n + 1)) (aeval c p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, add_zero]
  | monomial e a =>
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), algebraMap_eq,
      coeff_C_mul]
    refine mul_eq_zero_of_right _ ?_
    by_cases hs : ∃ i, 2 ≤ e i
    · obtain ⟨i, hi⟩ := hs
      refine top_J (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ?_)
      exact Ideal.mem_of_dvd _ (pow_dvd_pow _ hi) (h2 i)
    · push Not at hs
      have hh : (∏ i, c i ^ e i).IsHomogeneous (∑ i, 1 * e i) :=
        IsHomogeneous.prod _ _ _ fun i _ => (h1 i).pow (e i)
      refine hh.coeff_eq_zero ?_
      have hle : ∑ i, 1 * e i ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => by have := hs i; omega
      have ht : (top (n + 1)).degree = n + 1 := by
        simp [Finsupp.degree_eq_sum, top]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
      rw [ht]
      omega

/-- Upper unipotent matrix. -/
def uni {R : Type u} [CommRing R] (b : R) : SL2 R :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

section
variable {R S : Type u} [CommRing R] [CommRing S]
theorem uni00 (b : R) : (uni b).1 0 0 = 1 := rfl
theorem uni01 (b : R) : (uni b).1 0 1 = b := rfl
theorem uni10 (b : R) : (uni b).1 1 0 = 0 := rfl
theorem uni11 (b : R) : (uni b).1 1 1 = 1 := rfl
theorem map_entry (φ : R →+* S) (g : SL2 R) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.map φ g).1 i j = φ (g.1 i j) := rfl
theorem SL2.ext4 {g h : SL2 R} (h00 : g.1 0 0 = h.1 0 0) (h01 : g.1 0 1 = h.1 0 1)
    (h10 : g.1 1 0 = h.1 1 0) (h11 : g.1 1 1 = h.1 1 1) : g = h := by
  apply Subtype.ext
  apply Matrix.ext
  rw [Fin.forall_fin_two]
  exact ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩
theorem two_zero (φ : R →+* S) (h : (2 : R) = 0) : (2 : S) = 0 := by
  rw [← map_ofNat φ 2, h, map_zero]
end

theorem uni_mul {R : Type u} [CommRing R] (b c : R) : uni b * uni c = uni (b + c) := by
  apply SL2.ext4 <;> rw [mul_entry] <;> simp only [uni00, uni01, uni10, uni11] <;> ring

theorem act_uni {R : Type u} [CommRing R] {b : R} (hb : b ^ 2 = 0) (p : Poly R) :
    act (uni b) p = p := by
  have : act (uni b) = AlgHom.id R (Poly R) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [act_X0, uni00, uni10]
    · simp [act_X1, uni01, uni11, ← C_pow, hb]
  rw [this]; rfl

theorem zCup_uni {R : Type u} [CommRing R] (n : ℕ) (b : Fin n → R) (hb : ∀ i, b i ^ 2 = 0) :
    zCup n (fun i => uni (b i)) = C (∏ i, b i) * X 0 ^ n := by
  induction n with
  | zero => simp [zCup]
  | succ n ih =>
    simp only [zCup]
    rw [ih _ fun i => hb i.succ, act_uni (hb 0), Fin.prod_univ_succ]
    simp only [z, uni00, uni01, uni10, uni11, one_mul, zero_mul, C_0, add_zero, C_mul]
    ring

theorem uni_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (b : R) :
    Matrix.SpecialLinearGroup.map φ (uni b) = uni (φ b) := by
  apply SL2.ext4 <;> rw [map_entry] <;> simp only [uni00, uni01, uni10, uni11, map_one, map_zero]

/-- **`z^(n+1)` is not a coboundary**: `H^(n+1)(SL_2, Sym^(n+1)(V^(1))) ≠ 0` in characteristic 2. -/
theorem zPow_not_coboundary [CharP k 2] (n : ℕ) : ¬ (zPow k (n + 1)).IsCoboundary := by
  rintro ⟨h, hh⟩
  let A := MvPolynomial (Fin (n + 1)) k ⧸ J k (n + 1)
  let B := MvPolynomial (Fin n) k ⧸ J k n
  let π : MvPolynomial (Fin (n + 1)) k →ₐ[k] A := Ideal.Quotient.mkₐ k _
  let ρ : MvPolynomial (Fin n) k →ₐ[k] B := Ideal.Quotient.mkₐ k _
  have hπ (p) : π p = 0 ↔ p ∈ J k (n + 1) := Ideal.Quotient.eq_zero_iff_mem
  have two : (2 : k) = 0 := CharTwo.two_eq_zero
  have twoM : (2 : MvPolynomial (Fin (n + 1)) k) = 0 := two_zero C two
  have twoA : (2 : A) = 0 := two_zero (π : _ →+* A) twoM
  have twoP : (2 : Poly A) = 0 := two_zero C twoA
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective k (J k n)
    (coeff (Finsupp.single 0 (n + 1)) (h.val B fun i => uni (ρ (X i))))
  have key (c : Fin n → MvPolynomial (Fin (n + 1)) k) (h1 : ∀ i, (c i).IsHomogeneous 1)
      (h2 : ∀ i, c i ^ 2 ∈ J k (n + 1)) :
      coeff (Finsupp.single 0 (n + 1)) (h.val A fun i => uni (π (c i))) = π (aeval c p) := by
    let φ : B →ₐ[k] A := Ideal.Quotient.liftₐ (J k n) (π.comp (aeval c)) (by
      intro a ha
      have hle : J k n ≤ RingHom.ker (π.comp (aeval c)) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, map_pow, aeval_X]
        rw [← map_pow]
        exact (hπ _).2 (h2 i)
      exact hle ha)
    have hφ (q) : φ (ρ q) = π (aeval c q) := rfl
    have := h.natural B A φ fun i => uni (ρ (X i))
    simp only [uni_map] at this
    have e : (fun i => uni ((φ : B →+* A) (ρ (X i)))) = fun i => uni (π (c i)) := by
      funext i
      congr 1
      exact (hφ _).trans (by rw [aeval_X])
    rw [e] at this
    rw [this, coeff_map, ← hp]
    exact hφ p
  have hsq (i : Fin (n + 1)) : (π (X i)) ^ 2 = 0 := by
    rw [← map_pow]; exact (hπ _).2 (X_sq_mem _ i)
  have main := hh A fun i => uni (π (X i))
  have rhs : (zPow k (n + 1)).val A (fun i => uni (π (X i)))
      = C (∏ i, π (X i)) * X 0 ^ (n + 1) := zCup_uni _ _ hsq
  rw [rhs] at main
  simp only [dVal, sign twoP, one_mul, act_uni (hsq 0)] at main
  let c (j : Fin (n + 1)) (i : Fin n) : MvPolynomial (Fin (n + 1)) k :=
    if (i : ℕ) < j then X i.castSucc else if (i : ℕ) = j then X i.castSucc + X i.succ else X i.succ
  have hc (j : Fin (n + 1)) : Fin.contractNth j (· * ·) (fun i => uni (π (X i)))
      = fun i => uni (π (c j i)) := by
    funext i
    simp only [Fin.contractNth, c]
    split_ifs
    · rfl
    · rw [uni_mul, map_add]
    · rfl
  have hc1 (j i) : (c j i).IsHomogeneous 1 := by
    simp only [c]
    split_ifs
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
    · exact isHomogeneous_X _ _
  have hc2 (j i) : c j i ^ 2 ∈ J k (n + 1) := by
    simp only [c]
    split_ifs
    · exact X_sq_mem _ _
    · have : (X i.castSucc + X i.succ : MvPolynomial (Fin (n + 1)) k) ^ 2
          = X i.castSucc ^ 2 + X i.succ ^ 2 := by
        linear_combination (X i.castSucc * X i.succ) * twoM
      rw [this]
      exact add_mem (X_sq_mem _ _) (X_sq_mem _ _)
    · exact X_sq_mem _ _
  simp only [hc] at main
  have m2 := congrArg (coeff (Finsupp.single 0 (n + 1))) main
  rw [coeff_add, coeff_sum, key _ (fun i => isHomogeneous_X _ _) (fun i => X_sq_mem _ _)] at m2
  simp only [key _ (hc1 _) (hc2 _)] at m2
  rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, mul_one, ← map_prod, ← map_sum,
    ← map_add, ← sub_eq_zero, ← map_sub, hπ] at m2
  have m3 := top_J m2
  rw [coeff_sub, coeff_add, coeff_sum, top_aeval _ (fun i => isHomogeneous_X _ _)
    (fun i => X_sq_mem _ _), Finset.sum_eq_zero fun j _ => top_aeval _ (hc1 j) (hc2 j) p] at m3
  have ht : (∏ i, X i : MvPolynomial (Fin (n + 1)) k) = monomial (top (n + 1)) 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [top]
  rw [ht, coeff_monomial, if_pos rfl] at m3
  simp at m3

theorem zPow_isCocycle [CharP k 2] (n : ℕ) : (zPow k n).IsCocycle := by
  intro R _ _ g
  refine zCup_cocycle ?_ n g
  exact two_zero C (two_zero (algebraMap k R) CharTwo.two_eq_zero)

end Cochains

section LieAlgebra

/-- Adjoint action on `e`, modulo the identity, is the Frobenius twist. -/
theorem ad_e {R : Type u} [CommRing R] (h2 : (2 : R) = 0) (a b c d : R) :
    !![a, b; c, d] * !![0, 1; 0, 0] * !![d, -b; -c, a]
      = a ^ 2 • !![0, 1; 0, 0] + c ^ 2 • !![0, 0; 1, 0] + (a * c) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(a * c)) * h2
  · ring
  · linear_combination (-(c ^ 2)) * h2
  · ring

theorem ad_f {R : Type u} [CommRing R] (h2 : (2 : R) = 0) (a b c d : R) :
    !![a, b; c, d] * !![0, 0; 1, 0] * !![d, -b; -c, a]
      = b ^ 2 • !![0, 1; 0, 0] + d ^ 2 • !![0, 0; 1, 0] + (b * d) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(b ^ 2)) * h2
  · ring
  · linear_combination (-(b * d)) * h2

/-- Coadjoint vectors are matrices modulo scalars. The class of `M` contains a nilpotent
matrix exactly when `tr M = 0`, i.e. when it pairs to zero with `I ∈ sl_2`. -/
theorem trace_zero_iff_nilpotent {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
    (M : Matrix (Fin 2) (Fin 2) k) :
    M.trace = 0 ↔ ∃ c : k, (M - c • (1 : Matrix (Fin 2) (Fin 2) k)) ^ 2 = 0 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  constructor
  · intro ht
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq M.det (n := 2) (by norm_num)
    rw [Matrix.det_fin_two] at hc
    rw [Matrix.trace_fin_two] at ht
    refine ⟨c, ?_⟩
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hc + M 0 0 * ht - M 0 0 * c * h2
    · linear_combination M 0 1 * ht - M 0 1 * c * h2
    · linear_combination M 1 0 * ht - M 1 0 * c * h2
    · linear_combination hc + M 1 1 * ht - M 1 1 * c * h2
  · rintro ⟨c, hc⟩
    have hn : IsNilpotent (M - c • (1 : Matrix (Fin 2) (Fin 2) k)) := ⟨2, hc⟩
    have := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
    simp [Matrix.trace_fin_two] at this
    rw [Matrix.trace_fin_two]
    linear_combination this + c * h2

/-- If `U ≡ 1` modulo `I`, then `U^(4r) ≡ 1` modulo `I^4` in characteristic two. -/
theorem pow_four_mul_sub_one_mem {R : Type u} [CommRing R] (h2 : (2 : R) = 0) (I : Ideal R)
    (U : Matrix (Fin 2) (Fin 2) R) (hU : ∀ i j, (U - 1) i j ∈ I) (r : ℕ) (i j : Fin 2) :
    (U ^ (4 * r) - 1) i j ∈ I ^ 4 := by
  have mulmem {P Q : Ideal R} {A D : Matrix (Fin 2) (Fin 2) R} (hA : ∀ i j, A i j ∈ P)
      (hD : ∀ i j, D i j ∈ Q) (i j) : (A * D) i j ∈ P * Q := by
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hA i l) (hD l j)
  have hr (i j) : (U ^ r - 1) i j ∈ I := by
    rw [← mul_geom_sum]
    have := mulmem hU (Q := ⊤) (D := ∑ l ∈ Finset.range r, U ^ l) (fun _ _ => trivial) i j
    simpa using this
  have hm : (2 : Matrix (Fin 2) (Fin 2) R) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2, Matrix.ofNat_apply]
  have e : U ^ (4 * r) - 1 = (U ^ r - 1) * (U ^ r - 1) * ((U ^ r - 1) * (U ^ r - 1)) := by
    have : (U ^ r - 1) * (U ^ r - 1) * ((U ^ r - 1) * (U ^ r - 1))
        = U ^ r * U ^ r * U ^ r * U ^ r - 1
          + 2 * (-(2 * (U ^ r * U ^ r * U ^ r)) + 3 * (U ^ r * U ^ r) - 2 * U ^ r + 1) := by
      noncomm_ring
    rw [this, hm, zero_mul, add_zero]
    congr 1
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [e, show I ^ 4 = I * I * (I * I) by ring]
  exact mulmem (mulmem hr hr) (mulmem hr hr) i j

end LieAlgebra

section Formal
open Pretriangulated Limits
section Cone
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The lift in Corollary 3.4 stays nonzero after precomposition with `i`,
as needed in Corollary 4.3. -/
theorem selfExt_comp_ne_zero {K N : C} (t : K⟦(-2 : ℤ)⟧ ⟶ K) (i : K ⟶ N)
    (δ : N ⟶ K⟦(-2 : ℤ)⟧⟦(1 : ℤ)⟧)
    (hT : Triangle.mk t i δ ∈ distTriang C) (m : ℕ)
    (hv : ∃ v : K ⟶ N⟦(3 * m : ℤ)⟧, v ≠ 0)
    (h0 : ∀ w : K ⟶ N⟦(3 * m + 2 : ℤ)⟧, w = 0) :
    ∃ w : N ⟶ N⟦(3 * m : ℤ)⟧, i ≫ w ≠ 0 := by
  obtain ⟨v, hv⟩ := hv
  have hz : t ≫ v = 0 := by
    apply (shiftFunctor C (2 : ℤ)).map_injective
    rw [Functor.map_zero]
    have := h0 ((shiftFunctorCompIsoId C (-2 : ℤ) 2 (by norm_num)).inv.app K
      ≫ (shiftFunctor C (2 : ℤ)).map (t ≫ v)
      ≫ (shiftFunctorAdd' C (3 * m : ℤ) 2 (3 * m + 2) rfl).inv.app N)
    rw [← cancel_epi ((shiftFunctorCompIsoId C (-2 : ℤ) 2 (by norm_num)).inv.app K),
      ← cancel_mono ((shiftFunctorAdd' C (3 * m : ℤ) 2 (3 * m + 2) rfl).inv.app N)]
    simpa using this
  obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ hT v hz
  exact ⟨w, fun h => hv (hw.trans h)⟩

/-- Nonvanishing in degree `3m` and vanishing in degree `3m + 2` for `Ext(K,N)`
give a nonzero self-extension of the cone `N` in degree `3m`. -/
theorem selfExt_ne_zero {K N : C} (t : K⟦(-2 : ℤ)⟧ ⟶ K) (i : K ⟶ N) (δ : N ⟶ K⟦(-2 : ℤ)⟧⟦(1 : ℤ)⟧)
    (hT : Triangle.mk t i δ ∈ distTriang C) (m : ℕ)
    (hv : ∃ v : K ⟶ N⟦(3 * m : ℤ)⟧, v ≠ 0)
    (h0 : ∀ w : K ⟶ N⟦(3 * m + 2 : ℤ)⟧, w = 0) :
    ∃ v : N ⟶ N⟦(3 * m : ℤ)⟧, v ≠ 0 := by
  obtain ⟨w, hw⟩ := selfExt_comp_ne_zero t i δ hT m hv h0
  exact ⟨w, fun h => hw (by rw [h, comp_zero])⟩

end Cone

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]

/-- An equivalence compatible with shifts cannot match a category in which all self-Ext are
bounded above with one containing an object of unbounded self-Ext. -/
theorem no_equivalence {D : Type*} [Category D] [Preadditive D] [HasShift D ℤ]
    (hC : ∀ X : C, ∃ b : ℤ, ∀ n > b, ∀ f : X ⟶ X⟦n⟧, f = 0)
    (P : D) (hP : ∀ b : ℤ, ∃ n > b, ∃ f : P ⟶ P⟦n⟧, f ≠ 0)
    (F : D ⥤ C) [F.CommShift ℤ] [F.Faithful] [F.Additive] : False := by
  obtain ⟨b, hb⟩ := hC (F.obj P)
  obtain ⟨n, hn, f, hf⟩ := hP b
  apply hf
  apply F.map_injective
  rw [F.map_zero, ← cancel_mono ((F.commShiftIso n).hom.app P), zero_comp]
  exact hb n hn _

end Formal

end PGL2AtTwo

#print axioms PGL2AtTwo.zPow_isCocycle
#print axioms PGL2AtTwo.zPow_not_coboundary
#print axioms PGL2AtTwo.trace_zero_iff_nilpotent
#print axioms PGL2AtTwo.ad_e
#print axioms PGL2AtTwo.ad_f
#print axioms PGL2AtTwo.pow_four_mul_sub_one_mem
#print axioms PGL2AtTwo.selfExt_comp_ne_zero
#print axioms PGL2AtTwo.selfExt_ne_zero
#print axioms PGL2AtTwo.no_equivalence
