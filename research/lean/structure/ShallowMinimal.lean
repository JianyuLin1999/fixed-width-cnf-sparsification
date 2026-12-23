import ShallowModel

/-!
# All edges in the example are inclusion-minimal
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


namespace Example
variable {F G : Finset (ℕ × ℕ)}

theorem antichain (hn : 0 < n) (hF : F ∈ fan n m) (hG : G ∈ fan n m)
    (hs : F ⊆ G) : F = G := by
  apply eq_of_subset_of_card_le hs
  rcases cases.mp hF with rfl | ⟨A,ha,i,_,rfl⟩
  · rw [size]
    exact ((rank hn m) G hG).2.2
  have ht := hs (show (A.card,i) ∈ edge A i from mem_insert_self _ _)
  rcases cases.mp hG with rfl | ⟨B,hb,j,_,rfl⟩
  · exact (outside ha i ht).elim
  have he := (mem_insert.mp ht).resolve_right (fun h => outside ha i ((part.mp hb).1 h))
  have hc : A.card = B.card := congrArg Prod.fst he
  rw [length ha,length hb,hc]

theorem minimal (hn : 0 < n) (m : ℕ) : trim (fan n m) = fan n m := by
  refine Subset.antisymm (trim_subset _) fun E he => ?_
  exact mem_filter.mpr ⟨he,fun F hf hs => antichain hn hf he hs⟩

theorem pivot (hn : 0 < n) (m : ℕ) : core (fan n m) (root n) = root n := by
  have hm : root n ∈ fan n m := mem_insert_self _ _
  refine Subset.antisymm (filter_subset _ _) fun v hv => ?_
  refine mem_filter.mpr ⟨hv,fun h => h _ hm Subset.rfl,?_⟩
  intro E he hs
  rwa [antichain hn he hm hs]

theorem full (hn : 0 < n) (hq : 0 < q) (hu : q ≤ 1) (hm : 1 ≤ m*q)
    (hf : F ∈ (root n).powerset.erase ∅) : fee q (fan n m) F = q^F.card := by
  obtain ⟨h,h'⟩ := mem_erase.mp hf
  have hs := mem_powerset.mp h'
  have hF := nonempty_iff_ne_empty.mpr h
  have hb : Based (fan n m) (board n m) := (rank hn m).base
  by_cases ht : F.card < n
  · have ha := part.mpr (show F ⊆ root n ∧ F.Nonempty ∧ F.card < n from ⟨hs,hF,ht⟩)
    let e (i : Fin m) : ℕ × ℕ := (F.card,i.val)
    have hi : Injective e := fun _ _ he => Fin.ext (congrArg Prod.snd he)
    exact petals hb hq hu hm hi (fun i h => outside ha i (hs h))
      (fun i => cases.mpr (.inr ⟨F,ha,i,i.isLt,rfl⟩)) hF
  have he : F = root n := eq_of_subset_of_card_le hs (by rw [size];omega)
  subst F
  obtain ⟨G,hc,hg,_⟩ := Half.optimal (based hb (root n)) q
  have hv : root n ∈ through (fan n m) (root n) := mem_filter.mpr ⟨mem_insert_self _ _,Subset.rfl⟩
  obtain ⟨T,ht',hs'⟩ := hc.1 (root n) hv
  refine le_antisymm (buy hb hq.le hF) (le_trans ?_ hg.le)
  rw [bill_sum]
  exact (pow_le_pow_of_le_one hq.le hu (card_le_card hs')).trans
    (single_le_sum (f:=fun B => q^B.card) (fun _ _ => by positivity) ht')

end Example

end
end Flagship.Containers.Routing.Traces
