import SoftRare

/-!
# Transporting the distribution to a prescribed block
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

def Witness (H : Graph V) (q b : ℝ) (n : ℕ) :=
  H.Nonempty ∧ Twin H ∧ ∃ μ : Average H, Rare μ q b n

def send (μ : Average H) (f : Finset V → Finset U) : Average (H.image f) where
  eval :=
    { toFun := fun g => μ.eval (g ∘ f)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun c g => map_smul μ.eval c (g ∘ f) }
  one := μ.one
  mono h := μ.mono (fun _ he => h _ (mem_image_of_mem f he))

theorem Witness.copy (hh : Witness H q b n) (hq : 0 < q) (hb : 0 ≤ b) (e : V ↪ U) :
    Witness (H.image (Finset.map e)) q b n := by
  obtain ⟨hn,ht,μ,hr⟩ := hh
  have hp : Patch H (Finset.map e) 0 e :=
    ⟨fun _ _ => card_map e,fun _ _ _ _ _ => (map_inter ..).symm⟩
  refine ⟨hn.image _,hp.twin ht,send μ (Finset.map e),?_⟩
  intro B _ h
  change (n:ℝ) * μ.eval (flag B ∘ Finset.map e) ≤ _
  rw [pull_flag]
  exact hr _ (filter_subset ..) (by simpa using hp.limited ht hq hb h)

theorem Witness.place [Fintype V] (hh : Witness H q b n) (hq : 0 < q) (hb : 0 ≤ b)
    (S : Finset U) (hs : S.card = Fintype.card V) :
    ∃ G : Graph U, Witness G q b n ∧ ∀ E ∈ G, E ⊆ S := by
  let e := Fintype.equivOfCardEq (α:=V) (β:=S) (by simpa using hs.symm)
  let f : V ↪ U := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  refine ⟨_,hh.copy hq hb f,?_⟩
  intro E he v hv
  obtain ⟨F,_,rfl⟩ := mem_image.mp he
  obtain ⟨u,_,rfl⟩ := mem_map.mp hv
  exact (e u).property

end
end Flagship.Containers.Routing.Soft.Families
