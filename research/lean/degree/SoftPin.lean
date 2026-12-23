import PolarInstant

/-!
# Fixing several coordinates in the exponential product law
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

theorem pin (hs : S ⊆ W) (f : Finset V → ℝ) (a : ℝ) :
    law W a (fun X => f X * bit (S ⊆ X)) =
      chance a ^ S.card * law W a (fun X => f (S ∪ X)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [bit]
  | @insert v S hv ih =>
    obtain ⟨hw,hs⟩ := insert_subset_iff.mp hs
    have he (X : Finset V) :
        f X * bit (insert v S ⊆ X) = f X * bit (S ⊆ X) * bit (v ∈ X) := by
      by_cases h : v ∈ X <;> simp [bit,insert_subset_iff,h]
    simp only [he]
    rw [fixing hw a (fun X => f X * bit (S ⊆ X))]
    have hh (X : Finset V) : S ⊆ insert v X ↔ S ⊆ X :=
      ⟨fun h y hy => (mem_insert.mp (h hy)).resolve_left (fun he => hv (he ▸ hy)),
       fun h => h.trans (subset_insert _ _)⟩
    simp only [hh,card_insert_of_notMem hv,insert_union]
    rw [ih hs (fun X => f (insert v X)),pow_succ']
    ring

theorem tally (W : Finset V) (a : ℝ) (f : Finset V → ℝ) :
    law W a (fun X => f X * countOn W X) =
      chance a * ∑ v ∈ W, law W a (fun X => f (insert v X)) := by
  have he (X : Finset V) : countOn W X = ∑ v ∈ W, bit (v ∈ X) := by
    rw [countOn,show W ∩ X = W.filter (fun v => v ∈ X) by ext; simp,←sum_boole]
    exact sum_congr rfl fun v _ => by by_cases h : v ∈ X <;> simp [bit,h]
  simp only [he,mul_sum]
  rw [law_sum W (fun v X => f X * bit (v ∈ X))]
  exact sum_congr rfl fun _ h => fixing h _ _

end
end Flagship.Containers.Routing.Soft
