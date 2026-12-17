import OrderLaw

/-!
# Any two edge orderings differ by a relabelling of the ground set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
namespace OrderLaw
variable {V U : Type*} [DecidableEq V] [DecidableEq U]
variable {W A B E F S T : Finset V} {P Q : Finset (Finset V)}
variable {v y : V} {f : Finset (Finset V) → ℝ}

def send (g : V → U) (P : Finset (Finset V)) := P.image (Finset.image g)

theorem Run.rename (h : Run W P) (g : V → U) (hg : Injective g) :
    Run (W.image g) (send g P) := by
  unfold send
  induction h with
  | empty => simp;exact .empty
  | grow h hv ih =>
    rw [image_insert,image_insert,image_insert]
    exact .grow ih (by simpa only [mem_image_of_mem,mem_image,hg.eq_iff,exists_eq_right] using hv)

theorem Run.matching (h : Run W P) (h' : Run A Q) (hc : W.card = A.card) :
    ∃ g : V → V, Set.InjOn g W ∧ W.image g = A ∧ send g P = Q := by
  induction h generalizing A Q with
  | empty =>
    cases h' with
    | empty => exact ⟨id,injective_id.injOn,by simp,by simp [send]⟩
    | grow _ hv => simp [card_insert_of_notMem hv] at hc
  | @grow W P v hp hv ih =>
    cases h' with
    | empty => simp [card_insert_of_notMem hv] at hc
    | @grow A Q y hq hy =>
      rw [card_insert_of_notMem hv,card_insert_of_notMem hy,Nat.add_left_inj] at hc
      obtain ⟨g,hg,ha,he⟩ := ih hq hc
      let j := fun w => if w = v then y else g w
      have hj (x) (hx : x ∈ W) : j x = g x := if_neg (fun h : x = v => hv (h ▸ hx))
      have hu : W.image j = A := (image_congr hj).trans ha
      have hjv : j v = y := if_pos rfl
      have ht : (insert v W).image j = insert y A := by rw [image_insert,hu,hjv]
      refine ⟨j,?_,ht,?_⟩
      · rw [coe_insert,Set.injOn_insert (show v ∉ (W : Set V) from hv)]
        refine ⟨fun x hx z hz hh => hg hx hz ((hj _ hx).symm.trans (hh.trans (hj _ hz))),?_⟩
        rintro ⟨x,hx,he⟩
        apply hy
        rw [←hu,←hjv,←he]
        exact mem_image_of_mem j hx
      have hj' : send j P = send g P :=
        image_congr fun X hx => image_congr fun z hz => hj z (hp.within hx hz)
      simpa only [send,image_insert,ht] using
        (congrArg (fun K => insert (insert y A) K) (hj'.trans he))

end OrderLaw

end
end Flagship.Containers.Routing.Universality.Pivot
