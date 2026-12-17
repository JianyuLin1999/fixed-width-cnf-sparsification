import PinProbability

/-!
# One sample works for all labelled templates and all small exceptional sets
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

def supply (G : Host n) (d : ℕ) (v : Fin n) (K L s : ℕ) (ω p : ℝ) (G₀ : Host n) :=
  ∀ W C o, goodShape W C K ω p → o ∈ W →
    let Q := pool G d v W.card s ((n-W.card)%d)
    (above W.card {v}).card ≤ 8*Q.card →
    ∀ X : Finset (Fin n), X.card*ω ≤ (n:ℝ) →
      found W C o L G₀ X (selected W o v Q)

theorem supply_likely (hp : 0 < p) (hu : p ≤ 1)
    (hx : RootScale n K L 0 (multiplier K) l ω a) (hn : 2*K ≤ n)
    (G : Host n) (d : ℕ) (v : Fin n) (s : ℕ) :
    typical n p 2 (supply G d v K L s ω p) := by
  let Q := fun W : Finset (Fin n) => pool G d v W.card s ((n-W.card)%d)
  let P := fun W C o G₀ => goodShape W C K ω p → o ∈ W →
    (above W.card {v}).card ≤ 8*(Q W).card →
    ∀ X : Finset (Fin n), X.card*ω ≤ (n:ℝ) → found W C o L G₀ X (selected W o v (Q W))
  have hh (W C o) (_ : W.card ≤ K) (_ : C.card ≤ K) (_ : C ⊆ pairs n) :
      typical n p (1+(K+2*K+(K+1*K+2))) (P W C o) := by
    by_cases h : goodShape W C K ω p ∧ o ∈ W ∧ (above W.card {v}).card ≤ 8*(Q W).card
    swap
    · exact typical.trivial fun _ hg ho hc => (h ⟨hg,ho,hc⟩).elim
    obtain ⟨hg,ho,hc⟩ := h
    have hr := rare_typical hp hu hx.rising hg ho hx.near hx.pos hx.moment
    have ht := many_likely hp hu hx hg ho hn (show Q W ⊆ above W.card {v} from filter_subset ..) hc
    refine (typical.both hr ht hx.large hp.le hu).weaken hp.le hu ?_
    intro F hF _ _ _ X hX
    rw [←hx.square] at hX
    exact find_of_counts (show selected W o v (Q W) ⊆ places W o {v} univ from filter_subset ..)
      (Nat.zero_lt_of_lt o.isLt) hp hx.pos hx.mult hg.1 hX hx.saving
      (by simpa using hF.2) (fun v hv r t => (hF.1 v r t hv).le)
  exact (typical.area hx.large hp.le hu K hh).weaken hp.le hu fun _ h W C o hg =>
    h W C o hg.1 hg.2.1 hg.2.2.2.1 hg

theorem all_supply (hp : 0 < p) (hu : p ≤ 1)
    (hx : RootScale n K L 0 (multiplier K) l ω a) (hn : 2*K ≤ n)
    (G : Host n) (d : ℕ) (v : Fin n) :
    typical n p 1 (fun G₀ => ∀ s ∈ range n, supply G d v K L s ω p G₀) :=
  typical.all (k:=1) (Nat.zero_lt_of_lt v.isLt) hp.le hu
    (by simp) (fun s _ => supply_likely hp hu hx hn G d v s)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
