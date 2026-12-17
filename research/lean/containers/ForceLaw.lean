import FutureEntropy

/-!
# Conditioning on a prescribed subset of a product sample
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

theorem pin (hs : S ⊆ W) (t : ℝ) (f : Finset V → ℝ) :
    law W t (fun Y => if S ⊆ Y then f Y else 0) =
      chance t ^ S.card * law W t (fun Y => f (S ∪ Y)) := by
  induction S using Finset.induction_on generalizing W f with
  | empty => simp
  | @insert v S hv ih =>
    obtain ⟨hw,hs⟩ := insert_subset_iff.mp hs
    have he : S ⊆ W.erase v :=
      fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx),hs hx⟩
    have hz : law (W.erase v) t (fun Y => if insert v S ⊆ Y then f Y else 0) = 0 := by
      conv_rhs => rw [← law_const (W.erase v) t 0]
      apply law_congr
      intro Y hY
      exact if_neg (fun hh => notMem_erase v W (hY (insert_subset_iff.mp hh).1))
    rw [←insert_erase hw,law_insert (notMem_erase v W),hz,law_insert (notMem_erase v W)]
    simp only [insert_subset_insert_iff hv,insert_union,union_insert,insert_idem,
      card_insert_of_notMem hv,pow_succ]
    rw [ih he (fun Y => f (insert v Y))]
    ring

theorem pin_legal (hs : S ⊆ W) (H : Graph V) (t : ℝ) (X : Finset V) :
    law W t (fun Y => if S ⊆ Y then okay H (X ∪ Y) else 0) =
      chance t ^ S.card * Z H W t (X ∪ S) := by
  simp only [pin hs t (fun Y => okay H (X ∪ Y)),Z,union_assoc]

theorem pin_fail (ht : 0 ≤ t) (hs : S ⊆ W) (H : Graph V) (X : Finset V) :
    chance t ^ S.card * (1 - Z H W t (X ∪ S)) ≤ 1 - Z H W t X := by
  have hm := law_mono (W := W) ht
    (f := fun Y => if S ⊆ Y then 1-okay H (X ∪ Y) else 0)
    (g := fun Y => 1-okay H (X ∪ Y)) (fun Y _ => by
      split
      · exact le_rfl
      unfold okay
      split <;> norm_num)
  rw [pin hs t (fun Y => 1-okay H (X ∪ Y)),
    law_sub' (fun _ => 1),law_sub' (fun _ => 1),law_const] at hm
  simpa only [Z,union_assoc] using hm

end Sprinkle

end
end Flagship.Containers.Routing
