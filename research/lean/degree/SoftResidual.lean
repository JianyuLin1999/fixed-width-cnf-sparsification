import SoftSpending

/-!
# A lower bound for all edges receiving less than one unit
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable {J : Type} {I : Finset J} {o : J → Offer V}

def below (H : Graph V) (I : Finset J) (o : J → Offer V) :=
  H.filter fun E => paid I o E < 1

theorem residual_price (hb : Based H W) (ht : Twin H) (hq : 0 < q)
    (hn : 0 < n) (hr : Resistant H q (cap n) n (q*W.card))
    (hv : ∀ j ∈ I, (o j).valid H W q) (hd : budget I o + 2 < n) :
    Heavy q (q*W.card/2) (below H I o) := by
  let K := I.filter fun j => (o j).rate ≤ 1
  let L := I.filter fun j => ¬(o j).rate ≤ 1
  have hK : K ⊆ I := filter_subset ..
  have hL : L ⊆ I := filter_subset ..
  have h (D) (hs : D ⊆ I) : budget D o + 2 < n :=
    lt_of_le_of_lt (add_le_add (budget_mono hv hs) le_rfl) hd
  have h₁ := fast_reached (I:=L) (o:=o) (fun _ hj => hv _ (hL hj)) hb ht hq
    (fun _ hj => lt_of_not_ge (mem_filter.mp hj).2) hn (h L hL)
  refine hr (reached n H L o) (fun _ he => le_trans (by decide : 2 ≤ 9)
    (ht.size _ (mem_filter.mp he).1)) h₁ _ (filter_subset ..) ?_
  intro A hA ha
  obtain ⟨E,he,hE⟩ := slow_miss (I:=K) (o:=o) (fun _ hj => hv _ (hK hj))
    hb ht hq hn (fun _ hj => (mem_filter.mp hj).2) (h K hK) ha
  refine ⟨E,he,?_⟩
  by_cases hm : 1/(n:ℝ) ≤ paid L o E
  · exact .inr (mem_filter.mpr ⟨hA he,hm⟩)
  have hh : paid K o E + paid L o E = paid I o E :=
    sum_filter_add_sum_filter_not _ _ _
  exact .inl (mem_filter.mpr ⟨hA he,by linarith⟩)

/-- Pay for a part at the reciprocal of its passing rate per unit of coverage. -/
def Hard (H : Graph V) (W : Finset V) (q : ℝ) (n : ℕ) : Prop :=
  ∀ {J : Type} (I : Finset J) (o : J → Offer V),
    (∀ j ∈ I, (o j).valid H W q) → budget I o + 2 < n →
      Heavy q (q*W.card/2) (below H I o)

theorem Hard.cost (h : Hard H W q n) (hq : 0 < q) (hw : W.Nonempty)
    (hv : ∀ j ∈ I, (o j).valid H W q) (hc : ∀ E ∈ H, 1 ≤ paid I o E) :
    (n:ℝ) ≤ budget I o + 2 := by
  by_contra! hd
  have hx : below H I o = ∅ := eq_empty_iff_forall_notMem.mpr fun E he =>
    (mem_filter.mp he).2.not_ge (hc E (mem_filter.mp he).1)
  have hh := h I o hv hd ∅ (by simp [hx,Covers])
  rw [bill_none] at hh
  have := card_pos.mpr hw
  exact (not_lt_of_ge hh) (by positivity)

end
end Flagship.Containers.Routing.Soft.Families
