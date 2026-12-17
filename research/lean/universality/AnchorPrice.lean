import AnchorComplete

/-!
# The deterministic missing-edge cover bound
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {ν : Fin n → Fin m} {ι : Fin m → Fin n} {u₀ : Fin m}
variable {Λ Γ : Finset (Host n)} {I : Finset (Ticket n m)}

def preparedImages (H G : Host n) (ω p : ℝ) : Prop :=
  ∀ X : Finset (Fin n), X.card*ω ≤ (n:ℝ) →
    ∃ W : Finset (Fin n), 2*W.card ≤ n ∧ ∃ e, Anchors H G X W e ω p

theorem FeasibleAnchor.not_cheap (ha : FeasibleAnchor H G (exceptional (p/ω^6) Λ) W e Δ m ω p)
    (hΛ : Fragments.Covers Λ (rest (copies H) G)) (ht : Routing.bill (p/ω^6) Λ ≤ n) : False := by
  have hq : 0 ≤ p/ω^6 := div_nonneg ha.pos.le (by positivity)
  have he := trim_list hq (cover_admissible ha.input hΛ) ht ha.start
  obtain ⟨f,hf,hg⟩ := ha.avoid he
  obtain ⟨C,hc,h⟩ := hit_permutation hΛ hf.1
  have h₀ : f ∈ permits W e C H := mem_filter.mpr ⟨mem_univ _,hf,h⟩
  exact hg C (mem_filter.mpr ⟨hc,_,h₀⟩) h

theorem prepared_price (hn : 0 < n) (hp : 0 < p) (hu : 1 ≤ ω) (hΔ : anchorMargin Δ ≤ ω)
    (hh : H ⊆ pairs n) (hd : Deg H Δ) (hs : Sufficient H ω p)
    (hg : preparedImages H G ω p) :
    Heavy (p/ω^6) ((n:ℝ)/ω) (rest (copies H) G) := by
  intro Λ hΛ
  by_contra! h
  have hq : 0 ≤ p/ω^6 := div_nonneg hp.le (by positivity)
  have hω : 0 < ω := by linarith
  have hv : Valid Λ := fun C hc =>
    ⟨(hΛ.2 C hc).1,(cover_admissible hh hΛ C hc).2.1⟩
  have he := (exceptional_small hq hv).trans h.le
  obtain ⟨W,hw,f,hf⟩ := hg _ ((le_div_iff₀ hω).mp he)
  have hm : n ≤ 2*(univ \ W).card := by
    rw [card_sdiff_of_subset (subset_univ W),card_univ,Fintype.card_fin];omega
  have ha : FeasibleAnchor H G (exceptional (p/ω^6) Λ) W f Δ (univ \ W).card ω p :=
    ⟨hf,rfl,hm,hn,hp,hu,hΔ,hh,hd,hs⟩
  exact ha.not_cheap hΛ (h.le.trans (div_le_self (by positivity) hu))

end
end Flagship.Containers.Routing.Universality.Pivot
