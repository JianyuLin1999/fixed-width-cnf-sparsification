import WalkChoice
import ReverseDistance
import CloneLoss

/-!
# Exposing an edge up to its first missing vertex
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real

theorem top (a : ℝ) : chance a ≤ 1 := sub_le_self _ (exp_pos _).le

theorem force (ha : 0 ≤ a) (hv : v ∉ W) {f : Finset V → ℝ} (hf : Antitone f) :
    law W a (fun X => f (insert v X)) ≤ law (insert v W) a f := by
  have hl := law_mono (W:=W) (f:=fun X => f (insert v X)) (g:=f)
    ha (fun X _ => hf (subset_insert v X))
  rw [law_insert hv]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (top a))]

theorem missing (ha : 0 ≤ a) (he : E ⊆ W)
    {f : Finset V → ℝ} (hf : Antitone f) (hz : ∀ X, E ⊆ X → f X = 0)
    (hd : ∀ v ∈ E, law (W.erase v) a f ≤ c) :
    law W a f ≤ (1-(chance a)^E.card) * c := by
  induction E using Finset.induction_on generalizing W f with
  | empty =>
    rw [show f = fun _ => (0:ℝ) from funext fun X => hz X (empty_subset _),law_const]
    simp
  | @insert v E hv ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp he
    have hs : E ⊆ W.erase v :=
      fun u hu => mem_erase.mpr ⟨fun h => hv (h ▸ hu),h₂ hu⟩
    have hi : law (W.erase v) a (fun X => f (insert v X)) ≤
        (1-(chance a)^E.card) * c := by
      refine ih hs (fun _ _ h => hf (insert_subset_insert v h))
        (fun _ h => hz _ (insert_subset_insert v h)) ?_
      intro u hu
      have hn : v ≠ u := fun h => hv (h.symm ▸ hu)
      rw [erase_right_comm]
      have ht := force (v:=v) (W:=(W.erase u).erase v) ha (notMem_erase _ _) hf
      rw [insert_erase (mem_erase.mpr ⟨hn,h₁⟩)] at ht
      exact ht.trans (hd _ (mem_insert_of_mem hu))
    have ht := add_le_add
      (mul_le_mul_of_nonneg_left (hd v (mem_insert_self _ _)) (sub_nonneg.mpr (top a)))
      (mul_le_mul_of_nonneg_left hi (chance_nn ha))
    conv_lhs => rw [←insert_erase h₁,law_insert (notMem_erase _ _)]
    refine ht.trans_eq ?_
    rw [card_insert_of_notMem hv,pow_succ]
    ring

end
end Flagship.Containers.Routing.Half.Walk
