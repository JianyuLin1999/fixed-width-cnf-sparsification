import RepairPlan

/-!
# A finite set of first-step costs despite redundant empty splits
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def menu (H : Graph V) (w : V → ℝ) (W : Finset V) :=
  W.powerset.biUnion fun A => W.powerset.biUnion fun B =>
    {links H w A A, offer H w A B, rho H w A + rho H w B + 2*links H w A B,
      vol w A + rho H w B}

theorem menu_cases (H : Graph V) (w : V → ℝ) (ha : A ⊆ W) (hb : B ⊆ W)
    (h : e = links H w A A ∨ e = offer H w A B ∨
        e = rho H w A + rho H w B + 2*links H w A B ∨ e = vol w A + rho H w B) :
    e ∈ menu H w W := by
  refine mem_biUnion.mpr ⟨A,mem_powerset.mpr ha,mem_biUnion.mpr ⟨B,mem_powerset.mpr hb,?_⟩⟩
  simpa only [mem_insert,mem_singleton] using h

omit [DecidableEq V] in
theorem proper (hd : Disjoint A B) (ha : A ⊆ W) (hb : B ⊆ W) (hn : A.Nonempty) :
    B ⊂ W := by
  obtain ⟨i,hi⟩ := hn
  exact (ssubset_iff_of_subset hb).mpr ⟨_,ha hi,disjoint_left.mp hd hi⟩

theorem candidate (hw : ∀ i, 0 < w i) (p : Layout H w U e)
    (ih : ∀ Y, Y ⊂ W → Layout H w Y (rho H w Y)) (hu : U ⊆ W) :
    ∃ c ∈ menu H w W, Layout H w U c ∧ c ≤ e := by
  induction p with
  | clear A hf =>
    exact ⟨_, menu_cases H w hu hu (.inl rfl),.clear A hf, le_rfl⟩
  | block A B hd hf =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hu
    exact ⟨_,menu_cases H w ha hb (.inr (.inl rfl)),.block A B hd hf,le_rfl⟩
  | @join A B a b hd pa pb ia ib =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hu
    rcases eq_empty_or_nonempty A with rfl|hna
    · obtain ⟨c,hc,pc,h⟩ := ib hb
      rw [empty_union]
      exact ⟨c,hc,pc,by linarith only [pa.nn hw,links_nn hw H ∅ B,h]⟩
    rcases eq_empty_or_nonempty B with rfl|hnb
    · obtain ⟨c,hc,pc,h⟩ := ia ha
      rw [union_empty]
      exact ⟨c,hc,pc,by linarith only [pb.nn hw,links_nn hw H A ∅,h]⟩
    have qa := ih A (proper hd.symm hb ha hnb)
    have qb := ih B (proper hd ha hb hna)
    exact ⟨_,menu_cases H w ha hb (.inr (.inr (.inl rfl))),.join hd qa qb,
      add_le_add (add_le_add (pa.bound hw) (pb.bound hw)) le_rfl⟩
  | @erase A B b hd pb ib =>
    obtain ⟨ha,hb⟩ := union_subset_iff.mp hu
    rcases eq_empty_or_nonempty A with rfl|hna
    · obtain ⟨c,hc,pc,h⟩ := ib hb
      rw [empty_union]
      exact ⟨c,hc,pc,h.trans (le_add_of_nonneg_left (vol_nn hw ∅))⟩
    exact ⟨_,menu_cases H w ha hb (.inr (.inr (.inr rfl))),
      .erase _ hd (ih B (proper hd ha hb hna)),add_le_add le_rfl (pb.bound hw)⟩

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
