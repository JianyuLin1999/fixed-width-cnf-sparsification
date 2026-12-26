import DelayGrid

/-!
# Forcing a legal prefix and passing to all remaining edges
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem on_live (hl : Legal H X) (Y : Finset V) :
    Legal (live H X) Y ↔ Legal H (X ∪ Y) := by
  refine ⟨?_,live_legal⟩
  intro h E he hs
  obtain ⟨F,hf,hf'⟩ := (Pivotal.residual_cover hl).1 E he
  apply h F hf
  intro i hi
  rcases mem_union.mp (hs (hf' hi)) with hx|hy
  · obtain ⟨⟨_,_,rfl⟩,_⟩ := lives hf
    exact ((mem_sdiff.mp hi).2 hx).elim
  exact hy

theorem force_live (hl : Legal H X) (W : Finset V) (w : V → ℝ) (s : ℝ) (Y : Finset V) :
    score W (live H X) w s Y = score W H w s (X ∪ Y) := by
  unfold score
  refine congrArg (fun z : ℝ => z^96) (Profile.same ?_ _ _)
  intro U _
  simp only [okay,on_live hl,union_assoc]

theorem live_drift (hl : Legal H X) (W : Finset V) (w : V → ℝ) (s : ℝ) :
    gen W w (score W H w s) X = -drift W (live H X) w s := by
  rw [gen,drift,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [force_live hl,force_live hl,union_empty,union_singleton,←mul_neg,neg_sub]

theorem failed (hl : ¬ Legal H X) (W : Finset V) (w : V → ℝ) (s : ℝ) :
    score W H w s X = 0 := by
  rw [score,Precision.absent hl,zero_pow (by decide : (96:ℕ) ≠ 0)]

end
end Flagship.Containers.Routing.Delay
