/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter Topology

namespace Erdos1045

/-- $\Delta(z_1, \ldots, z_n) = \prod_{i \ne j} \lvert z_i - z_j\rvert$, over ordered pairs. -/
noncomputable def Δ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖

/-- The maximum of $\Delta$ over $z_1, \ldots, z_n$ with $\lvert z_i - z_j\rvert \le 2$. -/
noncomputable def M (n : ℕ) : ℝ :=
  sSup {d | ∃ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) ∧ Δ z = d}

section PommerenkeProof

open Real Matrix Polynomial

/-! ### Part 1: Euler's log-cosine integral and complex projection identity -/

private lemma periodic_log_cos : Function.Periodic (fun θ : ℝ => Real.log (Real.cos θ)) Real.pi := by
  intro θ
  dsimp only
  rw [Real.cos_add_pi, Real.log_neg_eq_log]

private lemma periodic_log_cos_two_pi :
    Function.Periodic (fun θ : ℝ => Real.log (Real.cos θ)) (2 * Real.pi) := by
  intro θ
  dsimp only
  rw [Real.cos_add_two_pi]

private lemma integral_log_cos_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.cos θ) = -Real.log 2 * Real.pi := by
  have hper := periodic_log_cos.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  simp only [zero_add] at hper
  rw [← hper]
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun x => Real.log (Real.cos x)) (Real.pi / 2) (a := 0) (b := Real.pi)
  have h1 : (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) := by ring
  have h2 : Real.pi - Real.pi / 2 = -(Real.pi / 2) + Real.pi := by ring
  rw [h1, h2] at hsub
  rw [← hsub]
  have hcos : ∀ x : ℝ, Real.log (Real.cos (x - Real.pi / 2)) = Real.log (Real.sin x) := by
    intro x
    rw [Real.cos_sub_pi_div_two]
  simp_rw [hcos]
  exact integral_log_sin_zero_pi

private lemma integral_log_cos_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (Real.cos θ) = -(2 * Real.pi) * Real.log 2 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := Real.pi) (c := 2 * Real.pi)
    (intervalIntegrable_log_cos (a := 0) (b := Real.pi))
    (intervalIntegrable_log_cos (a := Real.pi) (b := 2 * Real.pi))
  simp only [Function.comp_apply] at hsplit
  rw [← hsplit]
  have hshift : ∫ θ in Real.pi..(2 * Real.pi), Real.log (Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.cos θ) := by
    have h := periodic_log_cos.intervalIntegral_add_eq Real.pi 0
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [h2pi, zero_add] at h
    exact h
  rw [hshift, integral_log_cos_zero_pi]
  ring

private lemma intervalIntegrable_log_cos_sub (φ : ℝ) :
    IntervalIntegrable (fun θ : ℝ => Real.log (Real.cos (θ - φ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
  simpa using (intervalIntegrable_log_cos (a := 0 - φ) (b := 2 * Real.pi - φ)).comp_sub_right φ

private lemma re_exp_neg_mul_I_mul (w : ℂ) (θ : ℝ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * w).re = ‖w‖ * Real.cos (θ - Complex.arg w) := by
  have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  conv_lhs => rw [hw_polar]
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) *
        ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp (((Complex.arg w - θ : ℝ) : ℂ) * Complex.I) by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_sub, Real.cos_sub]
  ring

private lemma cos_sub_ne_zero_mem_codiscrete (φ : ℝ) :
    (fun θ : ℝ => Real.cos (θ - φ)) ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ := by
  have ha : AnalyticOnNhd ℝ (fun θ : ℝ => Real.cos (θ - φ)) Set.univ :=
    fun x _ => Real.analyticAt_cos.comp (analyticAt_id.sub analyticAt_const)
  exact ha.preimage_zero_mem_codiscrete (x := φ) (by simp)

private lemma integral_log_two_mul_re_proj (w : ℂ) (hw : w ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log (2 * (Complex.exp (-(θ : ℂ) * Complex.I) * w).re) =
      2 * Real.pi * Real.log ‖w‖ := by
  set r : ℝ := ‖w‖
  set φ : ℝ := Complex.arg w
  have hr : 0 < r := norm_pos_iff.mpr hw
  simp_rw [re_exp_neg_mul_I_mul w]
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (2 * (r * Real.cos (θ - φ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.log (2 * r) + Real.log (Real.cos (θ - φ))) := by
    apply intervalIntegral.integral_congr_codiscreteWithin
    apply Filter.codiscreteWithin_mono (Set.subset_univ _)
    filter_upwards [cos_sub_ne_zero_mem_codiscrete φ] with θ hθ
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hθ
    rw [← mul_assoc, Real.log_mul (by positivity) hθ]
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_log_cos_sub φ),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (Real.cos (θ - φ)) =
      -(2 * Real.pi) * Real.log 2 := by
    rw [intervalIntegral.integral_comp_sub_right (f := fun x => Real.log (Real.cos x)) φ]
    have hper := periodic_log_cos_two_pi.intervalIntegral_add_eq (0 - φ) 0
    have h1 : 0 - φ + 2 * Real.pi = 2 * Real.pi - φ := by ring
    rw [h1, zero_add] at hper
    rw [hper, integral_log_cos_zero_two_pi]
  rw [hshift, Real.log_mul (by norm_num) hr.ne']
  ring

private lemma intervalIntegrable_log_two_mul_re_proj (w : ℂ) (hw : w ≠ 0) :
    IntervalIntegrable (fun θ : ℝ => Real.log (2 * (Complex.exp (-(θ : ℂ) * Complex.I) * w).re))
      MeasureTheory.volume 0 (2 * Real.pi) := by
  set r : ℝ := ‖w‖
  set φ : ℝ := Complex.arg w
  have hr : 0 < r := norm_pos_iff.mpr hw
  have hint : IntervalIntegrable
      (fun θ : ℝ => Real.log (2 * r) + Real.log (Real.cos (θ - φ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const.add (intervalIntegrable_log_cos_sub φ)
  refine hint.congr_ae ?_
  have hcod : ∀ᶠ θ in Filter.codiscreteWithin (Set.uIoc 0 (2 * Real.pi)),
      Real.log (2 * r) + Real.log (Real.cos (θ - φ)) =
        Real.log (2 * (Complex.exp (-(θ : ℂ) * Complex.I) * w).re) := by
    apply Filter.codiscreteWithin_mono (Set.subset_univ _)
    filter_upwards [cos_sub_ne_zero_mem_codiscrete φ] with θ hθ
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hθ
    rw [re_exp_neg_mul_I_mul w, ← mul_assoc, Real.log_mul (by positivity) hθ]
  exact ae_restrict_le_codiscreteWithin measurableSet_uIoc hcod

private lemma intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun θ => ∑ j ∈ s, f j θ) MeasureTheory.volume a b :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using hfi.add hfs

private lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun θ => ∑ j ∈ s, f j θ) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ### Part 2: Hadamard determinant bound for entrywise-1-bounded matrices -/

private lemma det_sq_le_pow_of_abs_le_one {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    A.det ^ 2 ≤ (n : ℝ) ^ n := by
  let G : Matrix (Fin n) (Fin n) ℝ := Aᴴ * A
  have hG_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hG_herm : G.IsHermitian := hG_psd.isHermitian
  have hdet : G.det = A.det ^ 2 := by
    simp [G, Matrix.det_mul, sq]
  have htr : G.trace ≤ (n : ℝ) ^ 2 := by
    rw [Matrix.trace]
    have hdiag : ∀ k : Fin n, G k k ≤ (n : ℝ) := by
      intro k
      simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
      calc ∑ i : Fin n, A i k * A i k
          ≤ ∑ _i : Fin n, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have hi := hA i k
            nlinarith [abs_le.mp hi]
        _ = (n : ℝ) := by simp
    calc ∑ k : Fin n, G k k ≤ ∑ _k : Fin n, (n : ℝ) := Finset.sum_le_sum fun k _ => hdiag k
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hsum_eig : ∑ i : Fin n, hG_herm.eigenvalues i ≤ (n : ℝ) ^ 2 := by
    have h := hG_herm.trace_eq_sum_eigenvalues
    simpa using h ▸ htr
  have hprod_eig : ∏ i : Fin n, hG_herm.eigenvalues i = A.det ^ 2 := by
    have h := hG_herm.det_eq_prod_eigenvalues
    simpa [hdet] using h.symm
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ hG_herm.eigenvalues i :=
    fun i _ => hG_psd.eigenvalues_nonneg i
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n => (1 / (n : ℝ))) hG_herm.eigenvalues
    (fun _ _ => by positivity)
    (by simp [hn_pos.ne'])
    hnn
  have hgm_pow : (∏ i : Fin n, hG_herm.eigenvalues i ^ (1 / (n : ℝ))) ^ n =
      ∏ i : Fin n, hG_herm.eigenvalues i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hG_psd.eigenvalues_nonneg i)]
    simp [hn_pos.ne']
  have harith : ∑ i : Fin n, (1 / (n : ℝ)) * hG_herm.eigenvalues i ≤ (n : ℝ) := by
    rw [← Finset.mul_sum]
    calc (1 / (n : ℝ)) * ∑ i : Fin n, hG_herm.eigenvalues i
        ≤ (1 / (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
      _ = (n : ℝ) := by field_simp
  have hgm_le : ∏ i : Fin n, hG_herm.eigenvalues i ^ (1 / (n : ℝ)) ≤ (n : ℝ) :=
    hamgm.trans harith
  have hgm_nonneg : 0 ≤ ∏ i : Fin n, hG_herm.eigenvalues i ^ (1 / (n : ℝ)) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hG_psd.eigenvalues_nonneg i) _
  rw [← hprod_eig, ← hgm_pow]
  exact pow_le_pow_left₀ hgm_nonneg hgm_le n

/-! ### Part 3: 1D Chebyshev-Vandermonde bound on $[-1, 1]$ -/

private lemma abs_eval_chebyshev_T_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |Polynomial.eval t (Polynomial.Chebyshev.T ℝ (k : ℤ))| ≤ 1 := by
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht.1 ht.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

private lemma sum_pred_range_mul_two (n : ℕ) (hn : 1 ≤ n) :
    2 * ∑ k : Fin n, ((k : ℕ) - 1) + 2 * (n - 1) = n * (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hih := ih (by omega)
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel] at hih ⊢
      have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      omega

private lemma prod_ordered_pairs_eq_vandermonde_sq {n : ℕ} (t : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |t i - t j|) = (Matrix.vandermonde t).det ^ 2 := by
  rw [Matrix.det_vandermonde, sq]
  have hsplit : ∀ i : Fin n,
      ∏ j ∈ Finset.univ.erase i, |t i - t j| =
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), |t j - t i|) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i), |t i - t j|) := by
    intro i
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (fun j : Fin n => i < j) ∪
        Finset.univ.filter (fun j : Fin n => j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_gt_or_lt
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
        (Finset.univ.filter (fun j : Fin n => j < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact abs_sub_comm (t i) (t j)
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i), |t i - t j|) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), |t j - t i| := by
    rw [Finset.prod_sigma' (s := (Finset.univ : Finset (Fin n)))
          (t := fun i => Finset.univ.filter (fun j : Fin n => j < i))
          (f := fun i j => |t i - t j|),
        Finset.prod_sigma' (s := (Finset.univ : Finset (Fin n)))
          (t := fun i => Finset.univ.filter (fun j : Fin n => i < j))
          (f := fun i j => |t j - t i|)]
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨j, i⟩, by simp [hp], rfl⟩
    · intro ⟨i, j⟩ _
      rfl
  rw [hswap]
  have habs_prod : ∀ a : ℝ, |a| * |a| = a * a := fun a => by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg a)]
  have hprod_abs : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), |t j - t i|) =
      |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (t j - t i)| := by
    rw [Finset.abs_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.abs_prod]
    congr 1
    ext j
    simp [Finset.mem_Ioi]
  rw [hprod_abs, habs_prod]

private lemma prod_two_mul_abs_sub_le {n : ℕ} (hn : 1 ≤ n)
    (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |2 * (t i - t j)|) ≤ 4 ^ n * (n : ℝ) ^ n := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k =>
    Polynomial.eval (t i) (Polynomial.Chebyshev.T ℝ (k : ℤ))
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k =>
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).coeff (j : ℕ)
  have hAC : A = Matrix.vandermonde t * C := by
    ext i k
    simp only [A, C, Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    have hdeg : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree < n := by
      rw [Polynomial.Chebyshev.natDegree_T]
      exact k.isLt
    rw [Polynomial.eval_eq_sum_range' hdeg]
    rw [Fin.sum_univ_eq_sum_range (fun j => t i ^ j * (Polynomial.Chebyshev.T ℝ (k : ℤ)).coeff j)]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hC_ut : C.BlockTriangular id := by
    intro j k hjk
    simp only [C, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.Chebyshev.natDegree_T]
    simpa [id] using hjk
  have hdetC : C.det = ∏ k : Fin n, (2 : ℝ) ^ ((k : ℕ) - 1) := by
    rw [Matrix.det_of_isUpperTriangular hC_ut]
    apply Finset.prod_congr rfl
    intro k _
    simp only [C, Matrix.of_apply]
    have hlc := Polynomial.Chebyshev.leadingCoeff_T ℝ (k : ℤ)
    rw [Polynomial.leadingCoeff, Polynomial.Chebyshev.natDegree_T] at hlc
    simpa using hlc
  have hdetA_sq : A.det ^ 2 =
      (Matrix.vandermonde t).det ^ 2 * (2 : ℝ) ^ (2 * ∑ k : Fin n, ((k : ℕ) - 1)) := by
    rw [hAC, Matrix.det_mul, mul_pow, hdetC]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm]
  have hA_bound : A.det ^ 2 ≤ (n : ℝ) ^ n :=
    det_sq_le_pow_of_abs_le_one hn A fun i k => abs_eval_chebyshev_T_le_one k (ht i)
  have hfactor : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |2 * (t i - t j)|) =
      (2 : ℝ) ^ (n * (n - 1)) * (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |t i - t j|) := by
    have h1 : ∀ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, |2 * (t i - t j)|) =
          (2 : ℝ) ^ (n - 1) * (∏ j ∈ Finset.univ.erase i, |t i - t j|) := by
      intro i
      simp_rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm (n - 1) n]
  rw [hfactor, prod_ordered_pairs_eq_vandermonde_sq]
  have hexp := sum_pred_range_mul_two n hn
  have hpow_eq : (2 : ℝ) ^ (n * (n - 1)) * (Matrix.vandermonde t).det ^ 2 =
      4 ^ (n - 1) * A.det ^ 2 := by
    rw [hdetA_sq,
      show (4 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (2 * (n - 1)) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
    calc (2 : ℝ) ^ (n * (n - 1)) * (Matrix.vandermonde t).det ^ 2
        = (2 : ℝ) ^ (2 * ∑ k : Fin n, ((k : ℕ) - 1) + 2 * (n - 1)) *
            (Matrix.vandermonde t).det ^ 2 := by rw [hexp]
      _ = (2 : ℝ) ^ (2 * (n - 1)) * ((Matrix.vandermonde t).det ^ 2 *
            (2 : ℝ) ^ (2 * ∑ k : Fin n, ((k : ℕ) - 1))) := by rw [pow_add]; ring
  rw [hpow_eq]
  calc (4 : ℝ) ^ (n - 1) * A.det ^ 2
      ≤ (4 : ℝ) ^ (n - 1) * (n : ℝ) ^ n := by gcongr
    _ ≤ (4 : ℝ) ^ n * (n : ℝ) ^ n := by
        gcongr
        · norm_num
        · omega

private lemma prod_two_mul_abs_sub_le_of_diam_two {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) (hx : ∀ i j, |x i - x j| ≤ 2) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |2 * (x i - x j)|) ≤ 4 ^ n * (n : ℝ) ^ n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let a : ℝ := Finset.univ.inf' hne x
  let b : ℝ := Finset.univ.sup' hne x
  obtain ⟨ia, _, hia⟩ := Finset.exists_mem_eq_inf' hne x
  obtain ⟨ib, _, hib⟩ := Finset.exists_mem_eq_sup' hne x
  have hab : b - a ≤ 2 := by
    have h := hx ib ia
    change b = x ib at hib
    change a = x ia at hia
    rw [hib, hia]
    linarith [(abs_le.mp h).2]
  let c : ℝ := (a + b) / 2
  let t : Fin n → ℝ := fun i => x i - c
  have ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    have h1 : a ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
    have h2 : x i ≤ b := Finset.le_sup' x (Finset.mem_univ i)
    exact ⟨by simp only [t, c]; linarith, by simp only [t, c]; linarith⟩
  have hsub : ∀ i j, x i - x j = t i - t j := fun i j => by simp [t]
  simp_rw [hsub]
  exact prod_two_mul_abs_sub_le hn t ht

/-! ### Part 4: Combining projection integral and 1D bound -/

private lemma delta_le_four_pow_mul_pow {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → ℂ) (hz : ∀ i j, ‖z i - z j‖ ≤ 2) :
    Δ z ≤ 4 ^ n * (n : ℝ) ^ n := by
  by_cases hinj : Function.Injective z
  · have hpos : 0 < Δ z := by
      unfold Δ
      apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j hj
      rw [Finset.mem_erase] at hj
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm))
    have hlog_delta : Real.log (Δ z) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.log ‖z i - z j‖ := by
      unfold Δ
      rw [Real.log_prod]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Real.log_prod]
        intro j hj
        rw [Finset.mem_erase] at hj
        exact (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm))).ne'
      · intro i _
        exact (Finset.prod_pos fun j hj => by
          rw [Finset.mem_erase] at hj
          exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm))).ne'
    let g : Fin n → Fin n → ℝ → ℝ := fun i j θ =>
      Real.log (2 * (Complex.exp (-(θ : ℂ) * Complex.I) * (z i - z j)).re)
    have hint_ij : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        IntervalIntegrable (g i j) MeasureTheory.volume 0 (2 * Real.pi) := by
      intro i j hj
      rw [Finset.mem_erase] at hj
      exact intervalIntegrable_log_two_mul_re_proj (z i - z j)
        (sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm))
    have hint_i : ∀ i : Fin n,
        IntervalIntegrable (fun θ => ∑ j ∈ Finset.univ.erase i, g i j θ)
          MeasureTheory.volume 0 (2 * Real.pi) := fun i =>
      intervalIntegrable_finset_sum (Finset.univ.erase i) (g i) 0 (2 * Real.pi) (hint_ij i)
    have hint_sum : IntervalIntegrable
        (fun θ => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_finset_sum Finset.univ
        (fun i θ => ∑ j ∈ Finset.univ.erase i, g i j θ) 0 (2 * Real.pi) (fun i _ => hint_i i)
    have h2pi_log : 2 * Real.pi * Real.log (Δ z) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j θ := by
      rw [hlog_delta, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [intervalIntegral_finset_sum Finset.univ
        (fun i θ => ∑ j ∈ Finset.univ.erase i, g i j θ) 0 (2 * Real.pi) (fun i _ => hint_i i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral_finset_sum (Finset.univ.erase i) (g i) 0 (2 * Real.pi) (hint_ij i)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_erase] at hj
      exact (integral_log_two_mul_re_proj (z i - z j)
        (sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm))).symm
    have hae_le : ∀ᵐ (θ : ℝ) ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j θ) ≤
          Real.log (4 ^ n * (n : ℝ) ^ n) := by
      have hae_pair : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
          ∀ᵐ (θ : ℝ) ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
            (Complex.exp (-(θ : ℂ) * Complex.I) * (z i - z j)).re ≠ 0 := by
        intro i j hj
        rw [Finset.mem_erase] at hj
        have hw : z i - z j ≠ 0 := sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm)
        have hr : 0 < ‖z i - z j‖ := norm_pos_iff.mpr hw
        have hcod : ∀ᶠ (θ : ℝ) in Filter.codiscreteWithin (Set.Ioc 0 (2 * Real.pi)),
            (Complex.exp (-(θ : ℂ) * Complex.I) * (z i - z j)).re ≠ 0 := by
          apply Filter.codiscreteWithin_mono (Set.subset_univ _)
          filter_upwards [cos_sub_ne_zero_mem_codiscrete (Complex.arg (z i - z j))] with θ hθ
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hθ
          rw [re_exp_neg_mul_I_mul]
          exact mul_ne_zero hr.ne' hθ
        exact ae_restrict_le_codiscreteWithin measurableSet_Ioc hcod
      have hae_all : ∀ᵐ (θ : ℝ) ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
            (Complex.exp (-(θ : ℂ) * Complex.I) * (z i - z j)).re ≠ 0 := by
        rw [MeasureTheory.ae_all_iff]
        intro i
        rw [MeasureTheory.ae_all_iff]
        intro j
        by_cases hj : j ∈ Finset.univ.erase i
        · filter_upwards [hae_pair i j hj] with θ hθ _
          exact hθ
        · filter_upwards with θ hj'
          exact (hj hj').elim
      filter_upwards [hae_all] with θ hθ
      let x : Fin n → ℝ := fun i => (Complex.exp (-(θ : ℂ) * Complex.I) * z i).re
      have hx_sub : ∀ i j, x i - x j = (Complex.exp (-(θ : ℂ) * Complex.I) * (z i - z j)).re := by
        intro i j
        simp only [x, mul_sub, Complex.sub_re]
      have hx_diam : ∀ i j, |x i - x j| ≤ 2 := by
        intro i j
        rw [hx_sub]
        have hnorm1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
          rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        calc |(Complex.exp (-(θ : ℂ) * Complex.I) * (z i - z j)).re|
            ≤ ‖Complex.exp (-(θ : ℂ) * Complex.I) * (z i - z j)‖ := Complex.abs_re_le_norm _
          _ = ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ * ‖z i - z j‖ := norm_mul _ _
          _ = ‖z i - z j‖ := by rw [hnorm1, one_mul]
          _ ≤ 2 := hz i j
      have hprod_pos : 0 < ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |2 * (x i - x j)| := by
        apply Finset.prod_pos
        intro i _
        apply Finset.prod_pos
        intro j hj
        rw [hx_sub]
        exact abs_pos.mpr (mul_ne_zero two_ne_zero (hθ i j hj))
      have hsum_eq_log : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j θ) =
          Real.log (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |2 * (x i - x j)|) := by
        rw [Real.log_prod]
        · apply Finset.sum_congr rfl
          intro i _
          rw [Real.log_prod]
          · apply Finset.sum_congr rfl
            intro j _
            simp only [g, hx_sub, Real.log_abs]
          · intro j hj
            rw [hx_sub]
            exact (abs_pos.mpr (mul_ne_zero two_ne_zero (hθ i j hj))).ne'
        · intro i _
          exact (Finset.prod_pos fun j hj => by
            rw [hx_sub]
            exact abs_pos.mpr (mul_ne_zero two_ne_zero (hθ i j hj))).ne'
      rw [hsum_eq_log]
      exact Real.log_le_log hprod_pos (prod_two_mul_abs_sub_le_of_diam_two hn x hx_diam)
    have hint_le : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j θ) ≤
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), Real.log (4 ^ n * (n : ℝ) ^ n) := by
      have h2pi_pos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [intervalIntegral.integral_of_le h2pi_pos, intervalIntegral.integral_of_le h2pi_pos]
      exact MeasureTheory.integral_mono_ae
        hint_sum.1
        intervalIntegrable_const.1
        hae_le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← h2pi_log] at hint_le
    have hlog_le : Real.log (Δ z) ≤ Real.log (4 ^ n * (n : ℝ) ^ n) := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      nlinarith
    exact (Real.log_le_log_iff hpos (by positivity)).mp hlog_le
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i₀, j₀, hzij, hne⟩ := hinj
    have hΔ0 : Δ z = 0 := by
      unfold Δ
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩)
      simp [hzij]
    rw [hΔ0]
    positivity

end PommerenkeProof

/-- Pommerenke [Po61]: $\Delta \le 2^{O(n)} n^n$. -/
theorem erdos_1045.variants.pommerenke :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → M n ≤ C ^ n * (n : ℝ) ^ n := by
  refine ⟨4, fun n hn => ?_⟩
  unfold M
  apply csSup_le
  · exact ⟨Δ (fun _ : Fin n => (0 : ℂ)), ⟨fun _ => 0, fun _ _ => by norm_num, rfl⟩⟩
  · rintro d ⟨z, hz, rfl⟩
    exact delta_le_four_pow_mul_pow hn z hz

end Erdos1045
