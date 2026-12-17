import Restore

/-! Transfer nonnegative tests to the reference product. The external test may
select both the coordinate and the point after reading the first letter. -/

open Finset
noncomputable section
namespace Flagship.Rescue
open Restore
variable {I A P : Type*} [DecidableEq I] [DecidableEq A] [Fintype A]
    {W : Finset (I → A)} {S : Finset I} {D : ℝ} {i j : I}

/-- Integration of an arbitrary nonnegative statistic via a pointwise fiber bound. -/
lemma integrate {X B : Type*} [DecidableEq B] [Fintype B]
    (V : Finset X) (f : X → B) (u : B → ℝ) (hu : ∀ b, 0 ≤ u b)
    (c : ℝ) (hc : ∀ b, ((V.filter fun x => f x = b).card : ℝ) ≤ c) :
    ∑ x ∈ V, u (f x) ≤ c * ∑ b, u b := by
  rw [← sum_fiberwise V f (fun x => u (f x)), mul_sum]
  apply sum_le_sum
  intro b _
  calc
    _ = ∑ _x ∈ V.filter (fun x => f x = b), u b := by
      exact sum_congr rfl fun x hx => congrArg u (mem_filter.mp hx).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc b) (hu b)

omit [DecidableEq I] in
lemma single (hW : W.Nonempty) (flat : Flat W S D) (hi : i ∉ S)
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) :
    ∑ w ∈ W, u (w i) ≤ (D / Fintype.card A * W.card) * ∑ a, u a := by
  apply integrate W (fun w => w i) u hu
  intro a
  have h := flat {i} (by simpa) (by simp) (by simp) (fun _ => a)
  simp only [atomMass, fiber, mem_singleton, forall_eq, card_singleton, pow_one] at h
  exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr hW : (0:ℝ) < W.card)).mp h

lemma pair (hW : W.Nonempty) (flat : Flat W S D) (hi : i ∉ S)
    (hj : j ∉ S) (hne : j ≠ i) (a b : A) :
    (((W.filter fun w => w i = a).filter fun w => w j = b).card : ℝ) ≤
      D / (Fintype.card A : ℝ)^2 * W.card := by
  have hc : ({j,i} : Finset I).card = 2 := by simp [hne]
  have h := flat {j,i} (by simp [hj, hi]) (by omega) hc.le
    (fun l => if l = j then b else a)
  have he : fiber W {j,i} (fun l => if l = j then b else a) =
      (W.filter fun w => w i = a).filter fun w => w j = b := by
    ext w
    simp [fiber, hne.symm, and_assoc, and_comm, and_left_comm]
  rw [atomMass, he, hc] at h
  exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr hW : (0:ℝ) < W.card)).mp h

/-- A nonnegative adaptive query to another slot. Each of the at most k
queries is a pair of a slot index and a point in that slot. This is a
counting form of (9), valid separately for each fixed seed. -/
theorem external [Nonempty A] (hW : W.Nonempty) (flat : Flat W S D)
    (hD : 0 ≤ D) (hi : i ∉ S)
    (L : A → Finset (I × P)) (k : ℕ) (len : ∀ a, (L a).card ≤ k)
    (other : ∀ a, ∀ z ∈ L a, z.1 ∉ S ∧ z.1 ≠ i)
    (v : P → A → ℝ) (hv : ∀ p a, 0 ≤ v p a)
    (r : ℝ) (hr : 0 ≤ r) (rare : ∀ p, ∑ b, v p b ≤ r * Fintype.card A) :
    ∑ w ∈ W, ∑ z ∈ L (w i), v z.2 (w z.1) ≤ D * r * k * W.card := by
  let N : ℝ := Fintype.card A
  have hN : 0 < N := by unfold N; positivity
  let c := D / N^2 * W.card
  have hc : 0 ≤ c := by unfold c; positivity
  rw [← sum_fiberwise W (fun w => w i) (fun w => ∑ z ∈ L (w i), v z.2 (w z.1))]
  calc
    _ ≤ ∑ _a : A, (k:ℝ) * (c * (r * N)) := by
      apply sum_le_sum
      intro a _
      let V := W.filter fun w => w i = a
      calc
        _ = ∑ w ∈ V, ∑ z ∈ L a, v z.2 (w z.1) := by
          apply sum_congr rfl
          intro w hw
          rw [(mem_filter.mp hw).2]
        _ ≤ ∑ _z ∈ L a, c * (r * N) := by
          rw [sum_comm]
          apply sum_le_sum
          intro z hz
          obtain ⟨hj, hne⟩ := other a z hz
          exact (integrate V (fun w => w z.1) (v z.2) (hv z.2) c
            (pair hW flat hi hj hne a)).trans
              (mul_le_mul_of_nonneg_left (rare z.2) hc)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast len a) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      change N * (k * (c * (r*N))) = _
      unfold c
      field_simp

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Nonempty A]

omit [DecidableEq I] in
/-- Transfer one nonnegative statistic, with its expectation bounded under
the reference law. This uses no independence of the coordinates in W. -/
lemma transfer (hW : W.Nonempty) (flat : Flat W S D) (hD : 0 ≤ D) (hi : i ∉ S)
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (R : ℝ)
    (bound : ∑ a, u a ≤ R * Fintype.card A) :
    ∑ w ∈ W, u (w i) ≤ D * R * W.card := by
  refine (single hW flat hi u hu).trans ?_
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ D / Fintype.card A * W.card)).trans
  have hA : (0:ℝ) < Fintype.card A := by positivity
  apply le_of_eq
  field_simp

/-- A sharp form of the local hit argument. The elementary identity
ρ² ≤ (g−ρ)² + 2ρg avoids introducing a separate exceptional set. -/
theorem necessary (hW : W.Nonempty) (flat : Flat W S D)
    (hD : 0 ≤ D) (hi : i ∉ S)
    (L : Ω → A → Finset (I × P)) (k : ℕ) (len : ∀ o a, (L o a).card ≤ k)
    (other : ∀ o a, ∀ z ∈ L o a, z.1 ∉ S ∧ z.1 ≠ i)
    (v : P → A → ℝ) (hv : ∀ p a, 0 ≤ v p a)
    (r : ℝ) (hr : 0 ≤ r) (rare : ∀ p, ∑ b, v p b ≤ r * Fintype.card A)
    (g l : A → ℝ) (hl : ∀ a, 0 ≤ l a)
    (internal : ∑ a, l a ≤ r * k * Fintype.card A)
    (rescued : ∀ w ∈ W, g (w i) ≤ l (w i) +
      (∑ o, ∑ z ∈ L o (w i), v z.2 (w z.1)) / Fintype.card Ω)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (σ : ℝ)
    (variance : ∑ a, (g a - ρ)^2 ≤ σ * Fintype.card A) :
    ρ^2 ≤ D * σ + 4 * ρ * D * r * k := by
  have hvar := transfer hW flat hD hi (fun a => (g a - ρ)^2)
    (fun _ => sq_nonneg _) σ variance
  have hint := transfer hW flat hD hi l hl (r*k) internal
  have hext : (∑ w ∈ W, (∑ o, ∑ z ∈ L o (w i), v z.2 (w z.1)) /
      Fintype.card Ω) ≤ D * r * k * W.card := by
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity)]
    refine (sum_le_sum (fun o (_ : o ∈ (univ : Finset Ω)) =>
      external hW flat hD hi (L o) k (len o) (other o) v hv r hr rare)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
  have hg : ∑ w ∈ W, g (w i) ≤ 2 * D * r * k * W.card := by
    have h := sum_le_sum rescued
    rw [sum_add_distrib] at h
    linarith
  have hp : ∑ _w ∈ W, ρ^2 ≤ ∑ w ∈ W, ((g (w i) - ρ)^2 + 2*ρ*g (w i)) := by
    apply sum_le_sum
    intro w _
    nlinarith [sq_nonneg (g (w i))]
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hp
  apply le_of_mul_le_mul_left _ (by exact_mod_cast card_pos.mpr hW : (0:ℝ) < W.card)
  linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*ρ by positivity)]

end Flagship.Rescue
