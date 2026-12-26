import KernelDisintegrate

/-!
# Entropy disintegration and the observed colors
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem Split.chain (hs : Split p a b) (hf : Density W p f) :
    ent W p f = ent W a (Erasure.margin W b f) + ex W a (Erasure.margin W b f)
      (fun X => ent W b (Erasure.blue W b f X)) := by
  unfold ent
  rw [←hs.union hf (fun X => log (f X)),←ex_plus]
  refine ex_congr (fun X hx hm => ?_) (hs.margin hf)
  have hh := hs.blue hf hx hm
  rw [←hh.const (log (Erasure.margin W b f X)),←ex_plus]
  refine ex_congr (fun Y hy hY => ?_) hh
  have hh' : 0 < f (X ∪ Y) := (normal_pos hm).mp hY
  change log (f (X ∪ Y)) =
    log (Erasure.margin W b f X) + log (f (X ∪ Y)/Erasure.margin W b f X)
  rw [log_div hh'.ne' hm.ne']
  ring

def observe (b : ℝ) (l : Finset V → ℝ) (X Y : Finset V) :=
  avg X (redRate b) (fun R => avg Y eighth (fun B => l (R ∪ B)))

theorem Split.observed (hs : Split p a b) (hf : Density W p f) (l : Finset V → ℝ) :
    ex W a (Erasure.margin W b f) (fun X =>
      ex W b (Erasure.blue W b f X) (observe b l X)) =
      ex W (p*eighth) (proj W p eighth f) l := by
  rw [hs.joint hf (observe b l),proj_ex hf e_lt]
  have he := combine hs.total hs.survive W (fun X S => f X * l S)
  simp only [color,avg_scale] at he
  refine Eq.trans ?_ he
  refine avg_congr (fun X hx => ?_) a
  rw [avg_comm X W]
  unfold ex observe
  simp only [avg_scale]

end
end Flagship.Containers.Routing.Erasure
