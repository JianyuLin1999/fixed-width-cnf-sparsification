import DisjointRoutes

/-!
# Implementation of the selector by a circuit shared across the requests
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}
namespace Banks
variable [Fintype V] [Fintype X] [Fintype Z] [Fintype I] (Bnk : Banks X Z V)
variable {a : I → Ω → X} {z : I → Ω → Z}


omit [Fintype X] [Fintype I] [Fintype Z] in
theorem next_clear {J : Finset I} {i : I} (hi : i ∉ J)
    {d : Ω → Z} (hd : ∀ ω, Bnk.permits a z J i ω (d ω))
    (hc : Bnk.Clear a z J) :
    Bnk.Clear a (update z i d) (insert i J) := by
  intro u hu v hv w ω h h'
  rcases mem_insert.mp hu with rfl|hU <;> rcases mem_insert.mp hv with rfl|hV
  · rfl
  · have he : v ≠ u := by rintro rfl;contradiction
    simp only [fires,update_self,update_of_ne he] at h h'
    exact (hd ω v hV ⟨w,h,h'⟩).elim
  · have he : u ≠ v := by rintro rfl;contradiction
    simp only [fires,update_self,update_of_ne he] at h h'
    exact (hd ω u hU ⟨w,h',h⟩).elim
  · have he : u ≠ i := by rintro rfl;contradiction
    have he' : v ≠ i := by rintro rfl;contradiction
    simp only [fires,update_of_ne he,update_of_ne he'] at h h'
    exact hc u hU v hV w ω h h'

omit [Fintype I] [Fintype Z] in
theorem next_choices {J : Finset I} {i : I} (hi : i ∉ J) (d : Ω → Z) :
    choices (update z i d) (insert i J) ⊆ choices z J ∪ names d := by
  intro x hx
  simp only [choices,Set.mem_iUnion,Set.mem_union] at hx ⊢
  obtain ⟨u,hu,hx⟩ := hx
  rcases mem_insert.mp hu with rfl|hu
  · exact Or.inr (by simpa using hx)
  have he : u ≠ i := by rintro rfl;contradiction
  exact Or.inl ⟨u,hu,by simpa [update_of_ne he] using hx⟩

variable [LinearOrder Z] [Nonempty Z]

theorem routed (hs : Known S) (ha : ∀ i, Named S (a i) c) (J : Finset I)
    (hj : J.card ≤ Fintype.card Z) :
    ∃ z : I → Ω → Z, Bnk.Clear a z J ∧ Computes S (choices z J)
      (J.card * (Fintype.card Z *
        pickCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) c)) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => Classical.arbitrary _,by simp [Clear],?_⟩
    simpa [choices] using (given (Set.empty_subset S))
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi] at hj
    obtain ⟨z,hc,hw⟩ := ih (by omega)
    let T := S ∪ choices z J
    have hs' : Known T := hs.add _
    have hz : ∀ j ∈ J, Named T (z j) 0 := by
      intro j hj
      exact named_zero (fun x hx => Or.inr (Set.mem_iUnion.mpr
        ⟨j,Set.mem_iUnion.mpr ⟨hj,hx⟩⟩))
    have ha' : ∀ i, Named T (a i) c := fun j => (ha j).more Set.subset_union_left
    obtain ⟨d,hd,hw'⟩ := pick_first hs' (Bnk.permits a z J i)
      (Bnk.feasible hs' ha' J hz i) (Bnk.another a z J hj i)
    refine ⟨update z i d,Bnk.next_clear hi hd hc,?_⟩
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul]
    exact (hw.after hw'.compute).drop (next_choices hi d)

theorem schedule (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hj : Fintype.card I ≤ Fintype.card Z) :
    ∃ z : I → Ω → Z, Bnk.Clear a z univ ∧ Computes S (choices z univ)
      (scheduleCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) c) := by
  simpa only [card_univ,scheduleCost] using Bnk.routed hs ha univ (by simpa)

end Banks

end
end Typical.Circuit
