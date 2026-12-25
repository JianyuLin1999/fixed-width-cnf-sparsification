import JumpLast
import JumpLedger

/-!
# A price account for successive classes of the center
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
def outer (B : Finset V) (C : I → Finset V) (i : I) := C i \ B

def remain (B : Finset V) (C : I → Finset V) (R : Finset I) := B \ R.biUnion C

def cut (w : V → ℝ) (B : Finset V) (C : I → Finset V) (i : I) :=
  saving w (outer B C i)

def eligible (B : Finset V) (C : I → Finset V) (L R : Finset I) (E : Finset V) :=
  E.card ≤ L.card ∧ Strike E B ∧ allHit L C E ∧ ¬ Strike E (B ∩ R.biUnion C)

/-- Savings measured against the current price on the remaining part of B. -/
def funds (w : V → ℝ) (B : Finset V) (C : I → Finset V) (L R : Finset I) (m a : ℝ) :=
  ∃ G : Graph V, (∀ F ∈ G, F.Nonempty) ∧
    (∀ E, eligible B C L R E → ∃ F ∈ G, F ⊆ E) ∧
    a ≤ m * (mass w (remain B C R) * discountRate w (outer B C) R - Fragments.price w G)

variable {C : I → Finset V} {m : ℝ}

omit [DecidableEq I] in
theorem funds.weaken (h : funds w B C L R m b) (ha : a ≤ b) : funds w B C L R m a := by
  obtain ⟨G,h₁,h₂,h₃⟩ := h
  exact ⟨G,h₁,h₂,ha.trans h₃⟩

omit [DecidableEq I] in
theorem funds.bound (h : funds w B C L ∅ m a) (hm : 0 ≤ m)
    (hc : Costly H w T) (hb : Hits (singles B) H)
    (hh : ∀ i ∈ L, Hits (singles (C i)) H)
    (hr : ranked H W L.card) : a ≤ m*(mass w B-T) := by
  obtain ⟨G,h₁,h₂,h₃⟩ := h
  have hp : Hits G H := by
    refine ⟨fun E he => h₂ E ⟨(hr _ he).2.2,touches.mp hb E he,
      fun i hi => touches.mp (hh i hi) E he,?_⟩,h₁⟩
    simp [Strike]
  simp only [remain,biUnion_empty,sdiff_empty,discountRate,prod_empty,mul_one] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hc G hp) _) hm)

omit [DecidableEq I] in
theorem residual_hits (he : eligible B C L R E) (hR : R ⊆ L) :
    allHit R (outer B C) (E \ B) := by
  intro i hi
  refine residual_strike (he.2.2.1 i (hR hi)) ?_
  rintro ⟨v,hv,h⟩
  obtain ⟨hb,hc⟩ := mem_inter.mp h
  exact he.2.2.2 ⟨v,hv,mem_inter.mpr ⟨hb,mem_biUnion.mpr ⟨i,hi,hc⟩⟩⟩

omit [DecidableEq I] in
theorem at_end (hw : ∀ v, 0 < w v) (hl : Light w L (outer B C) ε) (hm : 0 ≤ m) :
    funds w B C L L m (m*mass w (remain B C L)/2) := by
  obtain ⟨G,hg,hn,hp⟩ := (last_offer hw hl).factor hw
    (show remain B C L ⊆ B from sdiff_subset)
  refine ⟨G,hn,?_,?_⟩
  · intro E he
    obtain ⟨v,hv,h⟩ := he.2.1
    have hs : E \ B ⊆ E.erase v := fun u hu => mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp hu).2 (eq ▸ h),(mem_sdiff.mp hu).1⟩
    have hh := card_le_card hs
    rw [card_erase_of_mem hv] at hh
    have h₁ := he.1
    have h₂ := card_pos.mpr (show E.Nonempty from ⟨v,hv⟩)
    exact hp E (leftover he.2.1 he.2.2.2) ⟨by omega,residual_hits he Subset.rfl⟩
  have hs := (rate_bounds hw hl (Subset.rfl : L ⊆ L)
    (b:=ε) (fun i hi => max_le hl.pos.le (by linarith only [hl.large i hi]))).2.2.2
  have hprice := mul_le_mul_of_nonneg_left hs (mass_nn hw (remain B C L))
  linarith only [mul_le_mul_of_nonneg_left hg hm,mul_le_mul_of_nonneg_left hprice hm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
