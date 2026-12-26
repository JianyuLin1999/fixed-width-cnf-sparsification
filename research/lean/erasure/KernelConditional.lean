import KernelChain

/-!
# The conditional dual bound after erasure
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

def later (W : Finset V) (b : ℝ) (l : Finset V → ℝ) (R : Finset V) :=
  log (avg W (b*eighth) (fun T => exp (l (R ∪ T))))

theorem Split.later_sum (hs : Split p a b) (W : Finset V) (l : Finset V → ℝ) :
    avg W (a*redRate b) (fun R => exp (later W b l R)) =
      avg W (p*eighth) (fun X => exp (l X)) := by
  have hh : ∀ R, exp (later W b l R) = avg W (b*eighth) (fun T => exp (l (R ∪ T))) :=
    fun R => exp_log (avg_pos (mul_pos hs.snd e_pos)
      ((mul_rate hs.snd e_lt).trans hs.snd_lt) (fun _ _ => exp_pos _))
  rw [avg_congr (fun R _ => hh R)]
  exact pair_union hs.survive W (fun X => exp (l X))

theorem Split.conditional (hs : Split p a b) (hf : Density W b f)
    (X : Finset V) (l : Finset V → ℝ) :
    ex W b f (observe b l X) ≤
      ent W (b*eighth) (proj W b eighth f) + avg X (redRate b) (later W b l) := by
  have he : ex W b f (observe b l X) =
      avg X (redRate b) (fun R =>
        ex W (b*eighth) (proj W b eighth f) (fun T => l (R ∪ T))) := by
    simp only [proj_ex hf e_lt]
    unfold ex observe
    rw [avg_comm X W]
    simp only [avg_scale]
  rw [he,←avg_const X (redRate b) (ent W (b*eighth) (proj W b eighth f)),←avg_plus]
  refine avg_le hs.gamma_pos.le (by linarith [hs.gamma_le]) ?_
  intro R _
  exact dual_le (hf.proj e_pos e_lt) (fun T => l (R ∪ T))

theorem Split.thin_chain (hs : Split p a b) (hf : Density W p f) :
    ent W (p*eighth) (proj W p eighth f) ≤ ent W a (Erasure.margin W b f)/8 +
      ex W a (Erasure.margin W b f) (fun X =>
        ent W (b*eighth) (proj W b eighth (Erasure.blue W b f X))) := by
  have ha := hs.margin hf
  refine dual_bound (hf.proj e_pos e_lt) (fun l => ?_)
  rw [←hs.observed hf]
  have hh := ha.le (g:=fun X => ex W b (Erasure.blue W b f X) (observe b l X))
    (h:=fun X => ent W (b*eighth) (proj W b eighth (Erasure.blue W b f X)) +
      avg X (redRate b) (later W b l))
    (fun X hx hm => hs.conditional (hs.blue hf hx hm) X l)
  rw [ex_plus] at hh
  have hu := dual_thin ha hs.gamma_pos hs.gamma_le (later W b l)
  rw [hs.later_sum] at hu
  linarith

end
end Flagship.Containers.Routing.Erasure
