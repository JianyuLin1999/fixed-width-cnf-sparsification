import JumpCharge

/-!
# Minimum price after a set of columns has been inspected
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
/-- Remaining obligations in columns outside S.  There is a shared hit,
and the columns already inspected have no shared hit. -/
def pending (L : Finset I) (P A : I → Finset V) (S : Finset I) (E : Finset V) :=
  Strike E (L.biUnion A) ∧ ¬Strike E (S.biUnion A) ∧
  ∀ i ∈ L, i ∉ S → Strike E (P i ∪ A i)

def bids (L : Finset I) (w : V → ℝ) (P A : I → Finset V) (S : Finset I) : Set ℝ :=
  { b | ∃ G : Graph V, Fragments.price w G ≤ b ∧ (∀ F ∈ G, F.Nonempty) ∧
    ∀ E, pending L P A S E → ∃ F ∈ G, F ⊆ E }

def bill (L : Finset I) (w : V → ℝ) (P A : I → Finset V) (S : Finset I) :=
  sInf (bids L w P A S)

variable {P A : I → Finset V}

omit [DecidableEq I] in
theorem bids_exist (L S : Finset I) (w : V → ℝ) (P A : I → Finset V) :
    (bids L w P A S).Nonempty := by
  refine ⟨_,singles (L.biUnion A),le_rfl,fun _ h => singles_full h,fun E h => ?_⟩
  obtain ⟨v,hv,hv'⟩ := h.1
  exact ⟨{v},mem_image_of_mem _ hv',singleton_subset_iff.mpr hv⟩

omit [DecidableEq I] in
theorem bids_nn (hw : ∀ v, 0 < w v) {b : ℝ} (hb : b ∈ bids L w P A S₀) : 0 ≤ b := by
  obtain ⟨_,hg,_⟩ := hb
  exact le_trans (sum_nonneg fun _ _ => prod_nonneg fun v _ => (hw v).le) hg

omit [DecidableEq I] in
theorem bill_le (hw : ∀ v, 0 < w v) {b : ℝ} (hb : b ∈ bids L w P A S₀) :
    bill L w P A S₀ ≤ b :=
  csInf_le ⟨0,fun _ h => bids_nn hw h⟩ hb

omit [DecidableEq I] in
theorem bill_last (hw : ∀ v, 0 < w v) (L : Finset I) (P A : I → Finset V) :
    bill L w P A L = 0 := by
  refine le_antisymm (bill_le hw ⟨∅,by simp [Fragments.price],by simp,?_⟩)
    (le_csInf (bids_exist _ _ _ _ _) fun _ h => bids_nn hw h)
  intro E h
  exact (h.2.1 h.1).elim

omit [DecidableEq I] in
theorem bill_first (hp : Costly H w 1) (hc : ∀ E ∈ H, pending L P A ∅ E) :
    1 ≤ bill L w P A ∅ := by
  refine le_csInf (bids_exist _ _ _ _ _) ?_
  rintro b ⟨G,hg,hn,hg'⟩
  exact le_trans (hp G ⟨fun E he => hg' E (hc E he),hn⟩) hg

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
