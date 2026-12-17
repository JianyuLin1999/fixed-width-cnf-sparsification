import CloneLoss

/-!
# It suffices to prove the avoidance bound at arbitrarily small prices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {m : ℕ} {D Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

def Intensity (V : Type*) (r : ℕ) (q κ b : ℝ) : Prop :=
  ∀ (W : Finset V) (A : Graph V), (∀ E ∈ A, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ r) →
    ∃ G, Covers G A ∧ κ * Fragments.price (fun _ => q) G ≤
      b * loss (Real.exp (κ*q)-1) A W

theorem intensify [Fintype V] (hm : 0 < m) (hq : 0 ≤ q) (hk : 0 ≤ κ)
    (h : Intensity (V × Fin m) r (q/m) κ b) : Intensity V r q κ b := by
  intro W H ha
  obtain ⟨J,hj,hb⟩ := h (W ×ˢ univ) (blow H m) (fun _ hd => within hd ha)
  obtain ⟨G,hg,hp⟩ := project_price hm hq hj
  refine ⟨G,hg,(mul_le_mul_of_nonneg_left hp hk).trans ?_⟩
  rwa [←mul_div_assoc,preserve hm] at hb

theorem remove_cutoff [Fintype V] (he : 0 < e) (hq : 0 < q) (hk : 0 ≤ κ)
    (h : ∀ m : ℕ, 0 < m → q/m < e → Intensity (V × Fin m) r (q/m) κ b) :
    Intensity V r q κ b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (q/e)
  have hmp := (div_pos hq he).trans hm
  have hp : 0 < m := by exact_mod_cast hmp
  apply intensify hp hq.le hk (h m hp ?_)
  rw [div_lt_iff₀ hmp,mul_comm]
  exact (div_lt_iff₀ he).mp hm

theorem upper_exp (hx : 0 ≤ x) (hu : x ≤ 1/2) : Real.exp x - 1 ≤ 2*x := by
  have hl : x < 1 := by linarith
  have h₀ : 1/(1-x) ≤ 1+2*x :=
    (div_le_iff₀ (by linarith : 0 < 1-x)).mpr (by nlinarith)
  linarith [Real.exp_bound_div_one_sub_of_interval hx hl]

theorem from_intensity (hk : 0 < κ) (hb : δ ≤ b) (hq : 0 < q) (hd : 0 < δ)
    (h : Intensity V r q κ b) (hr : ∀ E ∈ H, E.card ≤ r)
    (W : Finset V) : Maps H W q δ (2*b*κ) := by
  have hp := hd.trans_le hb
  rcases le_or_gt δ (2*b*κ*q) with hl|hl
  · exact trivial_maps hq.le hd hl _ _
  have hu : κ*q ≤ 1/2 := le_of_mul_le_mul_left (by linarith : b*(κ*q) ≤ b*(1/2)) hp
  let t := Real.exp (κ*q) - 1
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk hq))
  have hs : SmallGaps V r t q (δ/b) δ := by
    intro W A ha hl'
    obtain ⟨G,hg,hm⟩ := h W A ha
    refine ⟨G,hg,le_of_mul_le_mul_left ?_ hk⟩
    have hv : Real.log (1+t) = κ*q := by
      rw [show 1+t = Real.exp (κ*q) by unfold t;ring, Real.log_exp]
    rw [hv] at hl'
    refine hm.trans ((mul_le_mul_of_nonneg_left hl' hp.le).trans ?_)
    exact le_of_eq (by field_simp)
  obtain ⟨f,g,hr'⟩ := route ht hq.le hd.le ((div_le_one hp).mpr hb) hs hr (disjoint_empty_left W)
    (b := t*W.card) (by simpa using initial_bound ht.le H W)
  refine ⟨f,g, fun I hi hs => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hr' I hs (empty_subset _) (by simpa using hi)
  refine ⟨h₁,h₂, by simpa using h₃, (le_div_iff₀ hd).mpr ?_,h₅⟩
  have htu : t ≤ 2*(κ*q) := upper_exp (mul_pos hk hq).le hu
  calc
    _ = b * (δ/b * (f I).card) := by field_simp
    _ ≤ b * (t*W.card) := mul_le_mul_of_nonneg_left h₄ hp.le
    _ ≤ b * (2*(κ*q)*W.card) := by gcongr
    _ = _ := by ring

end
end Flagship.Containers.Routing
