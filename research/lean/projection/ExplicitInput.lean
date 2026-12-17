import SlotCertificate

/-!
# The positive uniform instance without any sampled incidences
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


def forbidden [Fintype V] (k : ℕ) (Z : Finset (Finset V)) :=
  (univ.powersetCard k : Finset (Finset V)).filter (· ∉ Z)

@[simp] theorem mem_forbidden [Fintype V] {Z : Finset (Finset V)} {U : Finset V} :
    U ∈ forbidden k Z ↔ U.card = k ∧ U ∉ Z := by
  simp [forbidden,mem_powersetCard]

theorem solution_uniform (hk : 2 ≤ k) :
    Uniform k (fun Z => Z ∈ solutions k d g w l) := by
  have hh : (fun Z => Z ∈ solutions k d g w l) =
      (fun Z => Z ∈ bases k d g w l k ∧
        ∀ b : Core k d g, ¬ coreSet b ⊆ Z) := by
    funext Z
    apply propext
    rw [solutions,mem_filter]
    have he : label Z = ∅ ↔ ∀ b : Core k d g, ¬ coreSet b ⊆ Z := by
      exact ⟨fun h b hs => notMem_empty b (h ▸ label_iff.mpr hs),
        fun h => eq_empty_of_forall_notMem fun b hb => h b (label_iff.mp hb)⟩
    rw [he]
  rw [hh]
  exact (base_uniform hk).and (Uniform.all fun b => uniform_clause (core_size b))

theorem solution_appears (hk : 2 ≤ k) (hg : 0 < g) (hl : 0 < l)
    (hv : k ≤ Fintype.card (Var k d g w l)) :
    Appears k (fun Z => Z ∈ solutions k d g w l) := by
  intro v
  obtain ⟨U,hu,he,hn⟩ := base_appears (by omega : 0 < k) hg hl hk hv v
  exact ⟨U,hu,he,fun hh => hn (mem_filter.mp hh).1⟩

variable [Fintype I] [DecidableEq I] [Fintype V]

theorem layer_property (A : Finset (Finset V)) :
    (fun Z => Z ∈ layer I A) = (fun Z => ∀ i, Cube.restrict (Prod.mk i) Z ∈ A) := by
  funext Z
  have hh (i : I) : Cube.restrict (Prod.mk i) Z = rows Z i := by ext; simp
  simp only [hh,layer_mem]

theorem layer_uniform {A : Finset (Finset V)} (h : Uniform k (fun Z => Z ∈ A)) :
    Uniform k (fun Z => Z ∈ layer I A) := by
  rw [layer_property]
  exact Uniform.all fun i => h.restrict (fun _ _ he => congrArg Prod.snd he)

theorem layer_appears {A : Finset (Finset V)} (h : Appears k (fun Z => Z ∈ A)) :
    Appears k (fun Z => Z ∈ layer I A) := by
  rw [layer_property]
  rintro ⟨i,v⟩
  exact h.push (f:=Prod.mk i) (fun _ _ he => congrArg Prod.snd he)
    (fun _ hh => hh i) v

theorem copies_layer (I : Type) [Fintype I] [DecidableEq I] (A : Finset (Finset V))
    (h : Uniform k (fun Z => Z ∈ A)) :
    (forbidden k (layer I A)).card ≤ Fintype.card I * (forbidden k A).card := by
  let B := fun i : I => (forbidden k A).image (fun U => U.image (Prod.mk i))
  have hh : forbidden k (layer I A) ⊆ univ.biUnion B := by
    intro Z hz
    obtain ⟨hz,hn⟩ := mem_forbidden.mp hz
    rw [layer_mem] at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hx := mt (h _).mpr hi
    push Not at hx
    obtain ⟨U,hu,he,hn⟩ := hx
    have he' : U.image (Prod.mk i) ⊆ Z := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact row_mem.mp (hu hv)
    have hc : (U.image (Prod.mk i)).card = k :=
      (card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)).trans he
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨U,mem_forbidden.mpr ⟨he,hn⟩,?_⟩⟩
    exact eq_of_subset_of_card_le he' (by omega)
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => (forbidden k A).card) (fun _ _ => card_image_le)).trans ?_
  simp

end
end Robust.Explicit
