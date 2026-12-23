import WalkReveal

/-!
# Avoidance at fixed transversal number via the first missing vertex
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

omit [DecidableEq V] in
theorem falling (H : Graph V) : Antitone (okay H) := by
  intro X Y h
  by_cases hh : Legal H Y
  · have hl : Legal H X := fun E he hs => hh E he (hs.trans h)
    simp [okay,hh,hl]
  simp only [okay,if_neg hh]
  split <;> norm_num

theorem outside (hv : v ∉ W) : law W a (okay H) = law W a (okay (cut H v)) := by
  apply law_congr
  intro X hx
  have ht : Legal H X ↔ Legal (cut H v) X := by
    refine ⟨fun h E he => h E (in_cut.mp he).1,?_⟩
    intro h E he hs
    exact h E (in_cut.mpr ⟨he,fun hm => hv (hx (hs hm))⟩) hs
  simp only [okay,ht]

theorem avoid (hr : ranked H W r) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (hc : 1-(chance a)^r ≤ exp (-(d*q))) :
    law W a (okay H) ≤ exp (-(d * τ q H)) := by
  induction W using Finset.strongInductionOn generalizing H with
  | _ W ih =>
    rcases H.eq_empty_or_nonempty with he|⟨E,he⟩
    · subst H
      have h : τ q (∅ : Graph V) = 0 := value_empty _
      rw [h,mul_zero,neg_zero,exp_zero]
      rw [show okay (∅ : Graph V) = fun _ => (1:ℝ) by funext X; simp [okay,Legal],law_const]
    obtain ⟨-,hs,hl⟩ := hr E he
    have ht : 1-(chance a)^E.card ≤ exp (-(d*q)) := by
      exact (sub_le_sub_left (pow_le_pow_of_le_one (chance_nn ha) (top a) hl) _).trans hc
    calc
      _ ≤ (1-(chance a)^E.card) * exp (-(d*(τ q H-q))) := by
        refine missing ha hs (falling _) (fun X hx => if_neg (fun h : Legal H X => h E he hx)) ?_
        intro v hv
        rw [outside (notMem_erase _ _)]
        have hb : τ q H ≤ q + τ q (cut H v) := buy hr (fun _ => hq) v
        exact (ih _ (erase_ssubset (hs hv)) (rank_cut hr v)).trans (exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hb]) hd)))
      _ ≤ exp (-(d*q)) * exp (-(d*(τ q H-q))) :=
        mul_le_mul_of_nonneg_right ht (exp_pos _).le
      _ = _ := by rw [←exp_add];congr 1;ring

theorem damage (hr : ranked H W r) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (hc : 1-(chance a)^r ≤ exp (-(d*q))) :
    d * τ q H ≤ loss (odds a) H W := by
  obtain ⟨hp,hl⟩ := log_okay (fun E he => (hr E he).1) ha W
  have hh := log_le_log hp (avoid hr ha hq hd hc)
  rw [hl,log_exp] at hh
  exact neg_le_neg_iff.mp hh

end
end Flagship.Containers.Routing.Half.Walk
