import SpectrumPrivate
import SpectrumProduct

/-!
# The total mass of points lying in at least two sets
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def twice (W : Finset V) (f : I → Finset V) (L : Finset I) :=
  W.filter fun v => ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ v ∈ f i ∧ v ∈ f j

omit [DecidableEq I] in
theorem mass_many (hw : ∀ v, 0 < w v) (L : Finset I) (f : I → Finset V)
    (h : ∀ i ∈ L, mass w (f i) ≤ M) : mass w (L.biUnion f) ≤ L.card * M := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [mass]
  | @insert i L hi ih =>
    specialize ih (fun j hj => h j (mem_insert_of_mem hj))
    have he : (insert i L).biUnion f = f i ∪ L.biUnion f := by ext; simp
    rw [he,card_insert_of_notMem hi,Nat.cast_succ]
    linarith [mass_union hw (f i) (L.biUnion f),h i (mem_insert_self _ _)]

theorem double_bound (hw : ∀ v, 0 < w v) (W : Finset V) (L : Finset I)
    (f : I → Finset V) (h : ∀ i j, i ≠ j → mass w (f i ∩ f j) ≤ M) :
    2 * mass w (twice W f L) ≤ L.card * ((L.card:ℝ)-1) * M := by
  induction L using Finset.induction_on with
  | empty =>
    have he : twice W f ∅ = ∅ := by ext; simp [twice]
    simp [he,mass]
  | @insert i L hi ih =>
    let g (j : I) := f i ∩ f j
    have hs : twice W f (insert i L) ⊆ twice W f L ∪ L.biUnion g := by
      intro v hv
      obtain ⟨hw,j,hj,k,hk,hjk,hj',hk'⟩ := mem_filter.mp hv
      rcases mem_insert.mp hj with rfl|hJ
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨k,(mem_insert.mp hk).resolve_left hjk.symm,mem_inter.mpr ⟨hj',hk'⟩⟩)
      rcases mem_insert.mp hk with rfl|hk
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hJ,mem_inter.mpr ⟨hk',hj'⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hw,j,hJ,k,hk,hjk,hj',hk'⟩)
    have hg : mass w (L.biUnion g) ≤ L.card * M :=
      mass_many hw _ _ fun j hj => h i j (fun eq => hi (eq ▸ hj))
    rw [card_insert_of_notMem hi,Nat.cast_succ]
    linarith [mass_mono hw hs,mass_union hw (twice W f L) (L.biUnion g)]

end
end Flagship.Containers.Routing.Precision.Spectrum
