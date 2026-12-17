import ReusePairTree

/-!
# Counting occurrences even in the presence of fixed inputs
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

structure Trace (H : Graph V) (W S C : Finset V) (π : V → R) (N : Graph R) : Prop where
  start : Legal H S
  inside : S ⊆ W
  free : C ⊆ W
  test : ∀ u ∈ C, ∀ v ∈ C, ¬ Legal H (insert u (insert v S)) ↔ ({π u,π v} : Finset R) ∈ N
  covers : ∀ E ∈ N, ∃ u ∈ C, ∃ v ∈ C, ({π u,π v} : Finset R) = E

variable {L : Finset (V × Fin m) → Prop}
variable {O M K D₀ : Finset (V × Fin m)} {J₀ : Graph (V × Fin m)}

theorem Trace.here (h : Trace H W S C π N) (hu : u ∈ C) (hv : v ∈ C) :
    insert u (insert v S) ⊆ W :=
  insert_subset (h.free hu) (insert_subset (h.free hv) h.inside)

theorem Trace.one_ok (h : Trace H W S C π N) (hn : Thin N) (hu : u ∈ C) :
    Legal H (insert u S) := by
  by_contra hf
  have ho := (h.test u hu u hu).mp (by simpa using hf)
  exact hn.1 (π u) (by simpa using ho)

theorem Trace.detect (h : Trace H W S C π N) (hr : ReadTree L O k)
    (he : ∀ X ⊆ W, Legal H X → L (sheet m X)) :
    Marks (π ∘ Prod.fst) (sheet m C) (sheet m S) L N := by
  intro u hu v hv hh
  have hu' := (mem_product.mp hu).1
  have hv' := (mem_product.mp hv).1
  apply (h.test _ hu' _ hv').mp
  intro hg
  refine hh (hr.down (he _ (h.here hu' hv') hg) ?_)
  exact insert_subset (mem_product.mpr ⟨mem_insert_self _ _,mem_univ _⟩)
    (insert_subset (mem_product.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),mem_univ _⟩)
      (Reused.up ((subset_insert _ _).trans (subset_insert _ _)) _))

theorem Trace.force (h : Trace H W S C π N) (hn : Thin N)
    (hr : ReadTree L O k) (hs : Simple H L)
    (he : ∀ X ⊆ W, Legal H X → L (sheet m X))
    {G : Graph R} (hg : Marks (π ∘ Prod.fst) (sheet m C) (sheet m S) L G) :
    N ⊆ G := by
  intro E hE
  obtain ⟨u,hu,v,hv,rfl⟩ := h.covers _ hE
  have hi := (h.test u hu v hv).mpr hE
  unfold Legal at hi
  push Not at hi
  obtain ⟨F,hF,hb⟩ := hi
  obtain ⟨D,hD,hj,hd⟩ := hs F hF
  have hz : ∀ z ∈ D, z.1 ∈ insert u (insert v S) :=
    fun z hz => hb (mem_product.mp (hD hz)).1
  have ha : ∀ w ∈ C, ¬D ⊆ sheet m (insert w S) :=
    fun w hw hh => hd (hr.down (he _ (insert_subset (h.free hw) h.inside) (h.one_ok hn hw)) hh)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (ha v hv)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (ha u hu)
  have hxu : x.1 = u := (mem_insert.mp (hz _ hx)).resolve_right
    (fun h' => hx' (mem_product.mpr ⟨h',mem_univ _⟩))
  have hyv : y.1 = v := by
    rcases mem_insert.mp (hz _ hy) with h'|h'
    · exact (hy' (mem_product.mpr ⟨mem_insert.mpr (.inl h'),mem_univ _⟩)).elim
    exact (mem_insert.mp h').resolve_right
      (fun hh => hy' (mem_product.mpr ⟨mem_insert_of_mem hh,mem_univ _⟩))
  have hd' : D ⊆ insert x (insert y (sheet m S)) := by
    intro z hZ
    rcases mem_insert.mp (hz z hZ) with ha'|ha'
    · exact mem_insert.mpr (.inl (hj hZ hx (ha'.trans hxu.symm)))
    rcases mem_insert.mp ha' with ha'|ha'
    · exact mem_insert_of_mem (mem_insert.mpr (.inl (hj hZ hy (ha'.trans hyv.symm))))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_product.mpr ⟨ha',mem_univ _⟩))
  have h₁ := hg x (mem_product.mpr ⟨hxu.symm ▸ hu,mem_univ _⟩)
    y (mem_product.mpr ⟨hyv.symm ▸ hv,mem_univ _⟩) (fun h => hd (hr.down h hd'))
  simpa [Function.comp,hxu,hyv] using h₁

theorem occurrence (h : Trace H W S C π N) (hn : Thin N) (hne : N.Nonempty)
    (hf : Model H W m r) : N.card < C.card*m := by
  obtain ⟨L,O,k,hr,_,_,hs,he⟩ := hf
  obtain ⟨G,hg,hw⟩ := pairs hr (he S h.inside h.start) hn (h.detect hr he)
  have hj := h.force hn hr hs he hg
  refine ((card_le_card hj).trans_lt (hw (hne.mono hj))).trans_le ?_
  exact (card_le_card (inter_subset_right (s₁:=O) (s₂:=sheet m C))).trans_eq
    (by simp [sheet])

end
end Flagship.Containers.Routing.Reused.Hierarchy
