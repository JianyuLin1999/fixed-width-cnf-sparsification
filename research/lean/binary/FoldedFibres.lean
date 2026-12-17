import FoldedSymbols

/-!
# Degree and pair multiplicity for the base system
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {f g : Vec p d} {z y : Vec p (K+1)}

theorem Frame.single (ha : Frame γ K L) (hr : r ≤ K) (hd : d ≤ K+r) (z : Vec p (K+1)) :
    (univ.filter (fun f : Vec p d => z ∈ symbols γ K L f)).card ≤ p^r := by
  by_cases hz : ∃ f : Vec p d, z ∈ symbols γ K L f
  · obtain ⟨f,hf⟩ := hz
    obtain ⟨i,_,hi⟩ := mem_image.mp hf
    obtain ⟨j,_,hij⟩ := exists_mem_ne (s := (univ : Finset (Fin L)))
      (by rw [card_univ,Fintype.card_fin];exact ha.rows) i
    rw [← vec_card p r,← card_univ]
    refine card_le_card_of_injOn (extra γ j hr) (fun _ _ => mem_univ _) ?_
    intro u hu v hv he
    exact ha.resolve hij.symm hr hd
      ((ha.fixed (mem_filter.mp hu).2 hi).trans (ha.fixed (mem_filter.mp hv).2 hi).symm) he
  simp [show ∀ f : Vec p d, z ∉ symbols γ K L f from not_exists.mp hz]

theorem Frame.unique (ha : Frame γ K L) (hd : d ≤ K+K) (hz : z ≠ y)
    (hf : z ∈ symbols γ K L f) (hf' : y ∈ symbols γ K L f)
    (hg : z ∈ symbols γ K L g) (hg' : y ∈ symbols γ K L g) : f = g := by
  obtain ⟨i,_,hi⟩ := mem_image.mp hf
  obtain ⟨j,_,hj⟩ := mem_image.mp hf'
  have hij : i ≠ j := fun he => hz (hi.symm.trans (he.symm ▸ hj))
  refine ha.resolve hij (le_refl K) hd (hi.trans (ha.fixed hg hi).symm) ?_
  funext k
  have he := congrFun (hj.trans (ha.fixed hg' hj).symm) k.succ
  simp only [symbol,Fin.cons_succ] at he
  exact he

theorem Frame.pair (ha : Frame γ K L) (hd : d ≤ K+K) (hz : z ≠ y) :
    (univ.filter (fun f : Vec p d => z ∈ symbols γ K L f ∧ y ∈ symbols γ K L f)).card ≤ 1 := by
  rw [card_le_one]
  intro f hf g hg
  obtain ⟨_,hf,hf'⟩ := mem_filter.mp hf
  obtain ⟨_,hg,hg'⟩ := mem_filter.mp hg
  exact ha.unique hd hz hf hf' hg hg'

end
end Flagship.Folded
