import RootSurplus

/-!
# A bounded closed neighbourhood with a distant boundary
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

theorem tightZone.support (ht : tightZone H ω p S W) (hn : 2 ≤ n)
    (hs : Sufficient H ω p) (hw : 1 ≤ ω) (hp : 0 < p) :
    W = S ∪ vertices (innerEdges H W) := by
  refine ht.no_split hn hs hw hp subset_union_left (union_subset ht.1 (inner_on H W)) ?_
  intro v hv y hy
  rcases mem_step.mp hy with rfl | ⟨E,he,_,hy⟩
  · exact hv
  exact mem_union_right _ (supported he hy)

theorem tightZone.size (ht : tightZone H ω p S W) (hn : 2 ≤ n)
    (hh : H ⊆ pairs n) (hs : Sufficient H ω p) (hu : 1 < ω) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : (n:ℝ) ≤ ω^L) : W.card ≤ (2*L+1)*S.card := by
  have h := (vertex_bound ((inner_sub H W).trans hh)).trans
    (Nat.mul_le_mul_left _ (ht.edges hn hs hu hp hp' hl))
  have he := congrArg Finset.card (ht.support hn hs hu.le hp)
  exact he.le.trans ((card_union_le ..).trans (by linarith))

theorem tightZone.radius (ht : tightZone H ω p (reach H o i) W) (hn : 2 ≤ n)
    (hs : Sufficient H ω p) (hw : 1 ≤ ω) (hp : 0 < p) (hk : W.card ≤ K) :
    W ⊆ reach H o (i+K) := by
  let A := fun t => W ∩ reach H o (i+t)
  have hx (t) : reach H o i ⊆ A t := subset_inter ht.1 (deeper (by omega) ..)
  have hy (t) : A t ⊆ W := inter_subset_left
  have hz (t) : A t ⊆ A (t+1) :=
    subset_inter (hy t) (inter_subset_right.trans (step_up H o (i+t)))
  have heu (t) (he : A (t+1) = A t) : W = A t := by
    refine ht.no_split hn hs hw hp (hx _) (hy _) ?_
    intro v hv y h
    have hh : y ∈ stepSet H v := by
      rcases mem_step.mp h with rfl | ⟨E,he,hv,hy⟩
      · exact mem_step.mpr (.inl rfl)
      exact mem_step.mpr (.inr ⟨E,inner_sub H W he,hv,hy⟩)
    have hw' : y ∈ W := by
      rcases mem_step.mp h with rfl | ⟨E,he,_,hy⟩
      · exact (mem_inter.mp hv).1
      exact (mem_filter.mp he).2 hy
    rw [←he]
    refine mem_inter.mpr ⟨hw',?_⟩
    rw [Nat.add_succ,reach]
    exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,hh⟩
  have hg (t) : W = A t ∨ t+1 ≤ (A t).card := by
    induction t with
    | zero => exact .inr (card_pos.mpr ⟨o,hx _ (self_reach ..)⟩)
    | succ t ih =>
      by_cases he : A (t+1) = A t
      · left;rw [he]; exact heu _ he
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hz t, Ne.symm he⟩)
      rcases ih with h|h
      · exact .inl (Subset.antisymm (h.symm ▸ hz t) (hy _))
      exact .inr (by omega)
  rcases hg K with h|h
  · exact h.le.trans inter_subset_right
  have := (card_le_card (hy K)).trans hk
  omega

theorem inner_reach (h : reach H o i ⊆ W) :
    reach H o i ⊆ reach (innerEdges H W) o i := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    have hi := ih ((step_up H o i).trans h)
    intro y hy
    rw [reach] at hy ⊢
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    refine mem_biUnion.mpr ⟨x,hi hx,mem_step.mpr ?_⟩
    rcases mem_step.mp hy with he | ⟨E,he,hx',hy'⟩
    · exact .inl he
    refine .inr ⟨E,mem_filter.mpr ⟨he,?_⟩,hx',hy'⟩
    intro v hv
    apply h
    rw [reach]
    exact mem_biUnion.mpr ⟨x,hx,mem_step.mpr (.inr ⟨E,he,hx',hv⟩)⟩

end
end Flagship.Containers.Routing.Universality.Pivot
