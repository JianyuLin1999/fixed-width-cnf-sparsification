import OrderCertificates
import PrefixWords
import Mathlib.Tactic

/-! Count a cover using a single budget for missing letters over all coordinates. -/
namespace Phase3.DensityCount
open BlockOptions Finset

/-- Exponential growth per block forced by a width-k certificate for every
denied letter and an aggregate denied fraction of at least 1/(2k). -/
noncomputable def base (k : ℕ) : ℝ := 2*(k:ℝ)^2/(2*(k:ℝ)^2-1)

theorem one_lt_base {k : ℕ} (hk : 0 < k) : 1 < base k := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (1:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [sq_nonneg ((k:ℝ)-1),h1]
  unfold base
  apply (lt_div_iff₀ (by linarith : 0 < 2*(k:ℝ)^2-1)).2
  linarith

/-- Summing the local certificate bounds before averaging allows an arbitrary
distribution of missing letters among the coordinates of a word. -/
theorem words {t k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (hk : 0 < k) (S : Finset (Word t A))
    (missing : ∀ w ∈ S, t * Fintype.card A ≤
      2*k * ∑ i : Fin t, (denied S w i).card)
    (cert : ∀ w ∈ S, ∀ i a, a ∈ denied S w i →
      ∃ T, T.card ≤ k ∧ BlocksExtension S w i a T) :
    (S.card : ℝ) ≤ ((Fintype.card A : ℝ) / base k)^t := by
  classical
  have hbase : 0 < base k := lt_trans zero_lt_one (one_lt_base hk)
  have qpos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  apply PrefixWords.count_of_total_options _ _ (div_pos qpos hbase)
  intro w hw
  let Q : ℝ := Fintype.card A
  let N : ℝ := Fintype.card (Order t)
  let d : Fin t → ℝ := fun i => (denied S w i).card
  have hmiss : (t : ℝ)*Q ≤ 2*(k:ℝ)*∑ i, d i := by
    dsimp only [d,Q]
    exact_mod_cast missing w hw
  have each (i : Fin t) : (∑ π : Order t, ((options S w π i).card : ℝ)) ≤
      N * (Q - d i/k) := OrderCertificates.sum_options S w i hk (cert w hw i)
  have localSum : (∑ i : Fin t, N*(Q - d i/k)) =
      N*((t:ℝ)*Q - (∑ i, d i)/k) := by
    rw [← mul_sum, sum_sub_distrib, ← sum_div]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have remaining : (t:ℝ)*Q - (∑ i, d i)/k ≤ (t:ℝ)*Q / base k := by
    unfold base
    rw [div_div_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*(k:ℝ)^2)).2
    field_simp
    nlinarith only [hmiss]
  calc
    _ ≤ ∑ i, N*(Q-d i/k) := sum_le_sum (fun i _ => each i)
    _ = _ := localSum
    _ ≤ N*(((t:ℝ)*Q)/base k) := mul_le_mul_of_nonneg_left remaining (Nat.cast_nonneg _)
    _ = _ := by dsimp only [N,Q]; ring

private theorem cover_from_words {t M : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (S : Fin M → Finset (Word t A)) (covers : ∀ w, ∃ o, w ∈ S o)
    {b : ℝ} (hb : 0 < b)
    (piece : ∀ o, ((S o).card : ℝ) ≤ ((Fintype.card A : ℝ)/b)^t) :
    b^t ≤ (M : ℝ) := by
  classical
  have union : univ.biUnion S = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨o, ho⟩ := covers w
    exact mem_biUnion.mpr ⟨o, mem_univ _, ho⟩
  have natBound : Fintype.card A ^ t ≤ ∑ o, (S o).card := by
    simpa only [union, card_univ, Word, Fintype.card_fun, Fintype.card_fin] using
      (Finset.card_biUnion_le (s := univ) (t := S))
  have realBound : (Fintype.card A : ℝ)^t ≤ ∑ o, ((S o).card : ℝ) := by
    exact_mod_cast natBound
  have bound := realBound.trans (sum_le_sum fun o _ => piece o)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow] at bound
  have qpos : 0 < (Fintype.card A : ℝ)^t := pow_pos (by exact_mod_cast Fintype.card_pos) _
  have bpos : 0 < b^t := pow_pos hb _
  rw [← mul_div_assoc, le_div_iff₀ bpos] at bound
  exact (le_of_mul_le_mul_left (a := (Fintype.card A : ℝ)^t) (by simpa [mul_comm] using bound) qpos)

/-- Every label word lies in at least one output. Overlap between outputs is allowed. -/
theorem outputs {t k M : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (hk : 0 < k) (S : Fin M → Finset (Word t A))
    (covers : ∀ w, ∃ o, w ∈ S o)
    (missing : ∀ o w, w ∈ S o → t * Fintype.card A ≤
      2*k * ∑ i : Fin t, (denied (S o) w i).card)
    (cert : ∀ o w, w ∈ S o → ∀ i a, a ∈ denied (S o) w i →
      ∃ T, T.card ≤ k ∧ BlocksExtension (S o) w i a T) :
    (base k)^t ≤ (M : ℝ) := by
  exact cover_from_words S covers (lt_trans zero_lt_one (one_lt_base hk))
    (fun o => words hk (S o) (missing o) (cert o))

/-- Keep the actual proportion of missing cells all the way through the
permutation and prefix count. Only positivity of the remaining fraction is needed. -/
theorem words_fraction_of_pos {t k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (hk : 0 < k) {θ : ℝ} (hstep : 0 < 1 - θ/(k:ℝ)^2) (S : Finset (Word t A))
    (missing : ∀ w ∈ S, θ*((t:ℝ)*Fintype.card A) ≤
      (k:ℝ) * ∑ i : Fin t, ((denied S w i).card : ℝ))
    (cert : ∀ w ∈ S, ∀ i a, a ∈ denied S w i →
      ∃ T, T.card ≤ k ∧ BlocksExtension S w i a T) :
    (S.card:ℝ) ≤ ((Fintype.card A:ℝ)/(1/(1 - θ/(k:ℝ)^2)))^t := by
  classical
  have qpos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  apply PrefixWords.count_of_total_options _ _ (div_pos qpos (one_div_pos.mpr hstep))
  intro w hw
  let Q : ℝ := Fintype.card A
  let N : ℝ := Fintype.card (Order t)
  let d : Fin t → ℝ := fun i => (denied S w i).card
  have hmiss : θ*((t:ℝ)*Q) ≤ (k:ℝ)*∑ i, d i := missing w hw
  have each (i : Fin t) : (∑ π : Order t, ((options S w π i).card : ℝ)) ≤
      N*(Q - d i/k) := OrderCertificates.sum_options S w i hk (cert w hw i)
  have localSum : (∑ i : Fin t, N*(Q - d i/k)) =
      N*((t:ℝ)*Q - (∑ i, d i)/k) := by
    rw [← mul_sum, sum_sub_distrib, ← sum_div]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have remaining : (t:ℝ)*Q - (∑ i, d i)/k ≤ (t:ℝ)*Q*(1 - θ/(k:ℝ)^2) := by
    field_simp
    nlinarith only [hmiss]
  calc
    _ ≤ ∑ i, N*(Q-d i/k) := sum_le_sum (fun i _ => each i)
    _ = _ := localSum
    _ ≤ N*((t:ℝ)*Q*(1 - θ/(k:ℝ)^2)) := mul_le_mul_of_nonneg_left remaining (Nat.cast_nonneg _)
    _ = _ := by dsimp only [N,Q]; rw [div_div_eq_mul_div, div_one]; ring

private theorem fraction_pos {k : ℕ} (hk : 0 < k) {θ : ℝ} (hθ1 : θ < 1) :
    0 < 1 - θ/(k:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (1:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [sq_nonneg ((k:ℝ)-1),h1]
  exact sub_pos.mpr ((div_lt_one (lt_of_lt_of_le zero_lt_one hs)).mpr (hθ1.trans_le hs))

theorem words_fraction {t k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (hk : 0 < k) {θ : ℝ} (_hθ : 0 ≤ θ) (hθ1 : θ < 1) (S : Finset (Word t A))
    (missing : ∀ w ∈ S, θ*((t:ℝ)*Fintype.card A) ≤
      (k:ℝ) * ∑ i : Fin t, ((denied S w i).card : ℝ))
    (cert : ∀ w ∈ S, ∀ i a, a ∈ denied S w i →
      ∃ T, T.card ≤ k ∧ BlocksExtension S w i a T) :
    (S.card:ℝ) ≤ ((Fintype.card A:ℝ)/(1/(1 - θ/(k:ℝ)^2)))^t :=
  words_fraction_of_pos hk (fraction_pos hk hθ1) S missing cert

theorem outputs_fraction_of_pos {t k M : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (hk : 0 < k) {θ : ℝ} (hstep : 0 < 1 - θ/(k:ℝ)^2)
    (S : Fin M → Finset (Word t A)) (covers : ∀ w, ∃ o, w ∈ S o)
    (missing : ∀ o w, w ∈ S o → θ*((t:ℝ)*Fintype.card A) ≤
      (k:ℝ) * ∑ i : Fin t, ((denied (S o) w i).card : ℝ))
    (cert : ∀ o w, w ∈ S o → ∀ i a, a ∈ denied (S o) w i →
      ∃ T, T.card ≤ k ∧ BlocksExtension (S o) w i a T) :
    (1/(1 - θ/(k:ℝ)^2))^t ≤ (M:ℝ) := by
  exact cover_from_words S covers (one_div_pos.mpr hstep)
    (fun o => words_fraction_of_pos hk hstep (S o) (missing o) (cert o))

theorem outputs_fraction {t k M : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (hk : 0 < k) {θ : ℝ} (_hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (S : Fin M → Finset (Word t A)) (covers : ∀ w, ∃ o, w ∈ S o)
    (missing : ∀ o w, w ∈ S o → θ*((t:ℝ)*Fintype.card A) ≤
      (k:ℝ) * ∑ i : Fin t, ((denied (S o) w i).card : ℝ))
    (cert : ∀ o w, w ∈ S o → ∀ i a, a ∈ denied (S o) w i →
      ∃ T, T.card ≤ k ∧ BlocksExtension (S o) w i a T) :
    (1/(1 - θ/(k:ℝ)^2))^t ≤ (M:ℝ) :=
  outputs_fraction_of_pos hk (fraction_pos hk hθ1) S covers missing cert

end Phase3.DensityCount
