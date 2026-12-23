import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

open MvPolynomial Finsupp Matrix

/-!
# Scalar descent and the positive-characteristic remainder

The field K may be the rational function field over the coefficient field.
The larger field E need not be a separable or finite extension.
-/

namespace RS

section Descent
variable {K E I J : Type*} [Field K] [Field E] [Algebra K E]

/-- A finite row relation over E descends to K.  No field trace is used. -/
theorem descend_rows (s : Finset I) (g : J → K) (r : I → J → K) (a : I → E)
    (h : ∀ j, algebraMap K E (g j) = ∑ i ∈ s, a i * algebraMap K E (r i j)) :
    ∃ b : I → K, ∀ j, g j = ∑ i ∈ s, b i * r i j := by
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  have hprod (x : K) (y : E) : π (y * algebraMap K E x) = π y * x := by
    rw [mul_comm y, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hid (x : K) : π (algebraMap K E x) = x := by
    simpa [hπ] using hprod x 1
  refine ⟨fun i => π (a i), fun j => ?_⟩
  simpa only [map_sum, hprod, hid] using congrArg π (h j)

/-- The equation obtained after differentiating the polynomial expansion
    with independent shift variables, and only then specializing the shift. -/
theorem critical_rows (s : Finset I) (g : J → K) (r : I → J → K) (a : I → E)
    (h : ∀ j, algebraMap K E (g j) + ∑ i ∈ s, a i * algebraMap K E (r i j) = 0) :
    g ∈ Submodule.span K (r '' (s : Set I)) := by
  have hreln : ∀ j, algebraMap K E (g j) = ∑ i ∈ s, (-a i) * algebraMap K E (r i j) := by
    intro j
    simpa only [neg_mul, Finset.sum_neg_distrib] using eq_neg_of_add_eq_zero_left (h j)
  obtain ⟨b, hb⟩ := descend_rows s g r (fun i => -a i) hreln
  have he : g = ∑ i ∈ s, b i • r i := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb]
  rw [he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, hi, rfl⟩)

end Descent

section PurePower
variable {K σ : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The coefficient identity for any polynomial in the shift variables.
    Its coefficient ring can itself be a polynomial ring. -/
theorem coeff_frobenius {R : Type*} [CommRing R] [CharP R p]
    (Q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (Q ^ p).coeff (p • m) = (Q.coeff m) ^ p := by
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.coeff_map,
    MvPolynomial.coeff_expand_smul _ (Fact.out : p.Prime).ne_zero]
  rfl

omit [Fact p.Prime] in
/-- A nonzero coefficient of a polynomial with zero gradient has all
    exponents divisible by the characteristic. -/
theorem support_divisible (P : MvPolynomial σ K) (hd : ∀ i, pderiv i P = 0)
    {m : σ →₀ ℕ} (hm : m ∈ P.support) (i : σ) : p ∣ m i := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  let d := m - Finsupp.single i 1
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have he : d + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
  have hei : d i + 1 = m i := by simpa using DFunLike.congr_fun he i
  have hz := MvPolynomial.coeff_pderiv (i := i) P d
  rw [hd, AddMonoidAlgebra.coeff_zero, he, ← Nat.cast_add_one, hei] at hz
  exact (CharP.cast_eq_zero_iff K p _).mp
    ((mul_eq_zero.mp hz.symm).resolve_left (MvPolynomial.mem_support_iff.mp hm))

/-- Full p-th root existence for a formal polynomial over a perfect field.
    Applied in the manuscript to the homogeneous piece of the pullback. -/
theorem pure_power [PerfectRing K p]
    (P : MvPolynomial σ K) (hd : ∀ i, pderiv i P = 0) :
    ∃ Q : MvPolynomial σ K, Q ^ p = P := by
  classical
  let divExp (m : σ →₀ ℕ) := Finsupp.mapRange (fun x : ℕ => x / p) (Nat.zero_div p) m
  let root := (frobeniusEquiv K p).symm
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial (divExp m) (root (P.coeff m)), ?_⟩
  calc
    _ = ∑ m ∈ P.support,
          (MvPolynomial.monomial (divExp m) (root (P.coeff m))) ^ p := by
        simpa only [frobenius_def] using map_sum (frobenius (MvPolynomial σ K) p)
          (fun m => MvPolynomial.monomial (divExp m) (root (P.coeff m))) P.support
    _ = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hdiv : p • divExp m = m := by
          ext i
          simpa [divExp, smul_eq_mul] using Nat.mul_div_cancel' (support_divisible p P hd hm i)
        have hr : root (P.coeff m) ^ p = P.coeff m :=
          (frobeniusEquiv K p).apply_symm_apply _
        rw [MvPolynomial.monomial_pow, hdiv, hr]
    _ = P := (MvPolynomial.as_sum P).symm

/-- The output root has the correct degree. A nonzero homogeneous
    result with zero gradient can occur only in degrees divisible by p. -/
theorem homogeneous_remainder [PerfectRing K p] (D : ℕ)
    (P : MvPolynomial σ K) (hd : ∀ i, pderiv i P = 0) (hh : P.IsHomogeneous D) :
    P = 0 ∨ (p ∣ D ∧ ∃ Q : MvPolynomial σ K, Q.IsHomogeneous (D / p) ∧ Q ^ p = P) := by
  classical
  by_cases hz : P = 0
  · exact Or.inl hz
  obtain ⟨Q, hQ⟩ := pure_power p P hd
  have hp := (Fact.out : p.Prime).pos
  have hqn : Q ≠ 0 := by
    intro h
    apply hz
    rw [← hQ, h, zero_pow hp.ne']
  have hdeg (m : σ →₀ ℕ) (hm : Q.coeff m ≠ 0) :
      p * Finsupp.weight (1 : σ → ℕ) m = D := by
    have hne : P.coeff (p • m) ≠ 0 := by
      rw [← hQ, coeff_frobenius p]
      exact pow_ne_zero p hm
    simpa only [map_nsmul, smul_eq_mul] using hh hne
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hqn
  refine Or.inr ⟨⟨_, (hdeg m (MvPolynomial.mem_support_iff.mp hm)).symm⟩, Q, ?_, hQ⟩
  intro s hs
  rw [← hdeg s hs, Nat.mul_div_cancel_left _ hp]

end PurePower

section Hankel
variable {K : Type*} [Field K] {n : ℕ}

/-- The moment matrix associated to a filter F. -/
noncomputable def filtered (x w : Fin n → K) (F : K → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => ∑ i, (w i * F (x i)) * x i ^ (a.val + b.val)

/-- Vanishing of the filtered Hankel determinant detects precisely the
    presence of a root of the filter among the supported points. -/
theorem hankel_filter (x w : Fin n → K) (F : K → K)
    (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0) :
    (filtered x w F).det ≠ 0 ↔ ∀ i, F (x i) ≠ 0 := by
  have he : filtered x w F =
      (vandermonde x).transpose * diagonal (fun i => w i * F (x i)) * vandermonde x := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [filtered, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.vandermonde_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  simp [hv, Finset.prod_ne_zero_iff, hw]

/-- Take a filtered Hankel matrix specified by the external moments, with
    equality to the inner moments required only on the used indices. -/
theorem moments_test (x w : Fin n → K) (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0)
    (s : Finset ℕ) (f M : ℕ → K)
    (hM : ∀ (a b : Fin n) (l : ℕ), l ∈ s →
      M (a.val + b.val + l) = ∑ i, w i * x i ^ (a.val + b.val + l)) :
    (Matrix.of fun a b : Fin n => ∑ l ∈ s, f l * M (a.val + b.val + l)).det ≠ 0 ↔
      ∀ i, (∑ l ∈ s, f l * x i ^ l) ≠ 0 := by
  rw [← hankel_filter x w (fun t => ∑ l ∈ s, f l * t ^ l) hx hw]
  suffices he : Matrix.of (fun a b : Fin n => ∑ l ∈ s, f l * M (a.val + b.val + l))
      = filtered x w (fun t => ∑ l ∈ s, f l * t ^ l) by rw [he]
  ext a b
  simp only [Matrix.of_apply, filtered]
  calc
    _ = ∑ l ∈ s, ∑ i, f l * (w i * x i ^ (a.val + b.val + l)) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hM a b l hl, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [pow_add _ (a.val + b.val)]
      ring

end Hankel
end RS

#print axioms RS.descend_rows
#print axioms RS.critical_rows
#print axioms RS.coeff_frobenius
#print axioms RS.support_divisible
#print axioms RS.pure_power
#print axioms RS.homogeneous_remainder
#print axioms RS.hankel_filter
#print axioms RS.moments_test

