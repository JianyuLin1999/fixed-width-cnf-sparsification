import PivotalChord

/-!
# A pointwise price bound without an ambient-size parameter
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem differential (hr : ranked H W r) (hr' : 0 < r) (hq : 0 ≤ q)
    (hb : 0 < b) (ha : b ≤ a) :
    ∃ G, Covers G H ∧ r * bill q G ≤ b * (Real.exp (r*q/b)-1) * instant H W a := by
  have hf : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  have ha' := hb.trans_le ha
  have hw : b ≤ odds a := ha.trans (by unfold odds; linarith [Real.add_one_le_exp a])
  have hw' := hb.trans_le hw
  have h := law_mono (W:=W) ha'.le
    (fun Z _ => bound_power (size_core hr Z) hr' hb hw hq)
  rw [law_scale,law_scale,←moment hf ha' q,core_total hf ha'] at h
  have hle : law W a (fun X => okay H X * (r * bill q (live H X))) ≤
      accept W a (Legal H) * (b*(Real.exp (r*q/b)-1)*instant H W a) := by
    have e : (fun X => okay H X * (r * bill q (live H X))) =
        (fun X => (r:ℝ) * (okay H X * bill q (live H X))) := by
      ext X
      ring
    rw [e,law_scale]
    apply le_of_mul_le_mul_left _ hw'
    rw [←mul_assoc,mul_comm (odds a) (r:ℝ)]
    exact h.trans_eq (by ring)
  obtain ⟨X,hx,hC⟩ := choose_mean hf ha'.le (g:=fun X => r * bill q (live H X)) hle
  exact ⟨_,residual_cover hx,hC⟩

theorem interval (hr : ranked H W r) (hr' : 0 < r) (hq : 0 ≤ q)
    (hb : 0 < b) (ht : b < t) :
    ∃ G, Covers G H ∧ (t-b) * r * bill q G ≤
      b * (Real.exp (r*q/b)-1) * (loss (odds t) H W - loss (odds b) H W) := by
  have hf (u) (hu : b ≤ u) := loss_rate (fun E he => (hr E he).1) (hb.trans_le hu) W
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => loss (odds x) H W) (instant H W) ht
    (fun x hx => (hf _ hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hf x hx.1.le)
  obtain ⟨G,hg,hp⟩ := differential hr hr' hq hb hu.1.le
  refine ⟨G,hg,?_⟩
  rw [he,←mul_div_assoc] at hp
  rw [mul_assoc,mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr ht)).mp hp

end Pivotal

end
end Flagship.Containers.Routing
