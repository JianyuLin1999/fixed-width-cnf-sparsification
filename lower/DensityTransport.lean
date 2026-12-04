import StandardModel

/-! Relabelling a finite clause set preserves its width, density and models. -/
namespace Phase3.DensityTransport
open StandardModel

def clauseEquiv {V W : Type*} (e : V ≃ W) : Clause V ≃ Clause W :=
  (e.prodCongr (Equiv.refl Bool)).finsetCongr

def rename {V W : Type*} (e : V ≃ W) (F : Formula V) : Formula W :=
  F.map (clauseEquiv e).toEmbedding

theorem mem_lit {V W : Type*} (e : V ≃ W) (c : Clause V) (v : W) (b : Bool) :
    (v,b) ∈ clauseEquiv e c ↔ (e.symm v,b) ∈ c := by
  change (v,b) ∈ c.map _ ↔ _
  constructor
  · intro hm
    obtain ⟨⟨x,a⟩,hx,he⟩ := Finset.mem_map.mp hm
    change (e x,a) = (v,b) at he
    cases he
    simpa using hx
  · intro hm
    exact Finset.mem_map.mpr ⟨(e.symm v,b),hm,Prod.ext (e.apply_symm_apply _) rfl⟩

theorem models_rename {V W : Type*} (e : V ≃ W) (F : Formula V) (w : W → Bool) :
    models (rename e F) w ↔ models F (w ∘ e) := by
  constructor
  · intro h c hc
    obtain ⟨⟨v,b⟩,hm,val⟩ := h _ (Finset.mem_map.mpr ⟨c,hc,rfl⟩)
    refine ⟨(e.symm v,b),(mem_lit e c v b).mp hm,?_⟩
    simpa using val
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨⟨v,b⟩,hm,val⟩ := h d hd
    refine ⟨(e v,b),(mem_lit e d (e v) b).mpr (by simpa using hm),val⟩

theorem proper {V W : Type*} (e : V ≃ W) {F : Formula V} (hp : Proper F) :
    Proper (rename e F) := by
  intro c hc v pos neg
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hc
  exact hp d hd (e.symm v) ((mem_lit ..).mp pos) ((mem_lit ..).mp neg)

theorem usesAll {V W : Type*} (e : V ≃ W) {F : Formula V} (hu : UsesAll F) :
    UsesAll (rename e F) := by
  intro v
  obtain ⟨c,hc,b,hm⟩ := hu (e.symm v)
  exact ⟨_,Finset.mem_map.mpr ⟨c,hc,rfl⟩,b,(mem_lit ..).mpr hm⟩

theorem width {V W : Type*} (e : V ≃ W) {F : Formula V} {k : ℕ}
    (hw : ∀ c ∈ F, c.card ≤ k) : ∀ c ∈ rename e F, c.card ≤ k := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hc
  exact (Finset.card_map _).le.trans (hw d hd)

end Phase3.DensityTransport
