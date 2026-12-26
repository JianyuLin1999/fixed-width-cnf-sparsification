import LogRankGain

/-!
# Recovering the two lower-time losses without truncation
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

def lossAt (H : Graph V) (W : Finset V) (p : ℝ) := -log (coin W p (okay H))

theorem entropy_recursion (hr : ranked H W r) (hq : 0 < q) (hp : 0 < P) (hu : P < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : scale r*q ≤ P*δ^2)
    (hx : 0 ≤ x) (hh : Heavy q x H) :
    (5/8 - 3*δ/8)*P*x + 2*(q*lossAt H W (P/8)) + 2*(q*lossAt H W (P/16)) ≤
      q*lossAt H W P := by
  classical
  have ht : Room P P := ⟨hp,hu,by linarith,le_rfl⟩
  have hk := independent_ideal hr.base
  obtain ⟨ht₀,_⟩ := initial_trial ht hk
  have he := action_rate hr hq ht hd hd' hl hx hh ht₀ (fun _ h => (mem_filter.mp h).2)
  have hr₀ := ent_inside (ht₀.prob.proj e_pos e_lt) hk (ht₀.inside.proj hk ht₀.prob e_lt)
  rw [action,ent_ordinary hk hp hu,independent_mass,independent_mass] at he
  rw [independent_mass,show P*eighth = P/8 by unfold eighth; ring] at hr₀
  rw [show P*eighth = P/8 by unfold eighth; ring] at he
  unfold lossAt
  linarith only [he,mul_le_mul_of_nonneg_left hr₀ hq.le]

end
end Flagship.Containers.Routing.Erasure
