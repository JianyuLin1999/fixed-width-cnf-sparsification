import JointCube

/-!
# Disjoint neighborhoods of restricted binary patterns
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

def toggled (X D : Finset V) : Finset V := (X \ D) ∪ (D \ X)

theorem mem_toggled : v₀ ∈ toggled X D ↔
    (v₀ ∈ X ∧ v₀ ∉ D) ∨ (v₀ ∈ D ∧ v₀ ∉ X) := by
  simp only [toggled,mem_union,mem_sdiff]

theorem toggled_cancel (h : toggled X A = toggled X B) : A = B := by
  ext v
  have ht := Finset.ext_iff.mp h v
  simp only [mem_toggled] at ht
  tauto

theorem toggled_collision (h : toggled X A = toggled Y B) :
    toggled X Y ⊆ A ∪ B := by
  intro v hv
  have ht := Finset.ext_iff.mp h v
  rw [mem_union]
  simp only [mem_toggled] at ht hv
  tauto

/-- A decoding ball may use any common family of error patterns. -/
theorem trace_packing (F : Finset (Finset V))
    (hs : ∀ i ∈ J, f i ⊆ S) (hf : ∀ A ∈ F, A ⊆ S)
    (hm : ∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card ≤ k)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → k < (toggled (f i) (f j)).card) :
    J.card * F.card ≤ 2^S.card := by
  let L := fun i => F.image (toggled (f i))
  have hp : (J : Set I).PairwiseDisjoint L := by
    intro i hi j hj hn
    refine disjoint_left.mpr fun X hx hy => ?_
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,he⟩ := mem_image.mp hy
    exact (hd i hi j hj hn).not_ge ((card_le_card (toggled_collision he.symm)).trans
      (hm A ha B hb))
  have hu : J.biUnion L ⊆ S.powerset := by
    intro X hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr (union_subset (sdiff_subset.trans (hs i hi))
      (sdiff_subset.trans (hf A ha)))
  have he (i) : (L i).card = F.card := card_image_of_injective _ fun _ _ h => toggled_cancel h
  have hh := card_le_card hu
  rw [card_biUnion hp,card_powerset] at hh
  simpa only [he,sum_const,smul_eq_mul] using hh

def oneError (S : Finset V) : Finset (Finset V) := insert ∅ (S.powersetCard 1)

theorem oneError_info (ha : A ∈ oneError S) : A ⊆ S ∧ A.card ≤ 1 := by
  rcases mem_insert.mp ha with rfl|ha
  · simp
  exact ⟨(mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2.le⟩

theorem oneError_card (S : Finset V) : (oneError S).card = S.card + 1 := by
  simp [oneError,card_insert_of_notMem,mem_powersetCard]

theorem trace_hamming (hs : ∀ i ∈ J, f i ⊆ S)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 2 < (toggled (f i) (f j)).card) :
    J.card * (S.card+1) ≤ 2^S.card := by
  rw [←oneError_card S]
  refine trace_packing (oneError S) hs (fun _ ha => (oneError_info ha).1) ?_ hd
  intro A ha B hb
  exact (card_union_le A B).trans (Nat.add_le_add (oneError_info ha).2 (oneError_info hb).2)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
