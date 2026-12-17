import HeadWitness

/-!
# An orientation hypothesis without rank in its conclusion suffices for logarithmic fingerprints
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


theorem chance_lower (ha : 0 ≤ a) : a / (a+1) ≤ chance a := by
  rw [chance,Real.exp_neg]
  have hi := (inv_le_inv₀ (Real.exp_pos a) (by positivity)).mpr (Real.add_one_le_exp a)
  refine le_trans ?_ (sub_le_sub_left hi 1)
  exact le_of_eq (by field_simp; ring)

theorem chance_half (ha : 0 ≤ a) (ha' : a ≤ 1) : a ≤ 2*chance a := by
  have hh := (div_le_iff₀ (by positivity : 0 < a+1)).mp (chance_lower ha)
  nlinarith [chance_nn ha]

theorem chance_rank (hk : 0 < k) : 1 ≤ 2*chance k := by
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hh := (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp
    (chance_lower (Nat.cast_nonneg k))
  by_contra! h
  nlinarith

/-- A static, two-intensity question. It is sufficient to use very small a. -/
def HeadBound (V : Type*) (r : ℕ) (a c b : ℝ) : Prop :=
  ∀ (W : Finset V) (H : Graph V), ranked H W r →
    ∃ J, Points W H J ∧ charge W a J ≤ b * loss (odds (c*a)) H W

theorem head_rate (hk : 0 < k) (hR : r ≤ 2^k)
    (hq : 0 < q) (ha : 4096*k*q ≤ 1) (hc : 0 < d)
    (h : HeadBound V r (4096*k*q) d b) :
    Intensity V r q (d*(4096*k)) (4*d*b) := by
  intro W A hr
  obtain ⟨J,hj,hu⟩ := h W A hr
  let z : ℝ := 4096*k*q
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨G,hg,hh⟩ := point_cover hk hr hR hq.le (le_refl z) hj
  have hl : z ≤ 4*(chance k * chance z) := by
    have ht := mul_le_mul (chance_rank hk) (chance_half hz.le ha)
      hz.le (by have hh' := chance_rank hk; linarith)
    linarith
  have hp := mul_le_mul_of_nonneg_right hl (bill_pos hq.le G)
  have hx := mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hu hq.le)) (show 0 ≤ 4*d by positivity)
  refine ⟨G,hg,?_⟩
  change d*(4096*k)*bill q G ≤ 4*d*b*loss (odds (d*(4096*k)*q)) A W
  rw [mul_assoc d (4096*k) q]
  apply le_of_mul_le_mul_left _ hq
  calc
    _ = d*(z*bill q G) := by unfold z; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hc.le
    _ = 4*d*(chance k*chance z*bill q G) := by ring
    _ ≤ _ := hx
    _ = _ := by ring

theorem head_maps (hk : 0 < k) (hR : r ≤ 2^k)
    (hq : 0 < q) (hδ : 0 < δ) (hc : 1 ≤ d) (hb : δ ≤ 4*d*b)
    (h : 4096*k*q ≤ 1 → HeadBound V r (4096*k*q) d b)
    (hr : ∀ E ∈ H, E.card ≤ r) (W : Finset V) :
    Maps H W q δ (2*(4*d*b)*(d*(4096*k))) := by
  have hd : 0 < d := by linarith
  rcases le_or_gt (4096*k*q) 1 with ha|ha
  · exact from_intensity (by positivity) hb hq hδ (head_rate hk hR hq ha hd (h ha)) hr W
  apply trivial_maps hq.le hδ
  have h₀ := mul_le_mul hc ha.le zero_le_one hd.le
  have h₁ := mul_le_mul hb h₀ (by norm_num) (hδ.trans_le hb).le
  linarith



end
end Flagship.Containers.Routing
