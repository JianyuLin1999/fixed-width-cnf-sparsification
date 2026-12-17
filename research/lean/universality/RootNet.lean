import RootPlain

/-!
# One event for all templates, roots, exclusions and exceptional sets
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

def exponentCap (K : ℕ) := 1+(K+2*K+(K+1*K+2))+1

structure RootScale (n K L M c l : ℕ) (ω a : ℝ) : Prop where
  large : 2 ≤ n
  mult : 1 ≤ c
  rising : 1 ≤ ω
  square : a^2 = ω
  pos : 0 < a
  near : (n:ℝ) ≤ (ω^8)^L
  moment : (n:ℝ)^(1+(1+(1+exponentCap K))) ≤ a^l
  thin : lowerScale K c ≤ ω^4
  loss : 2*lowerScale K c*overlapCost K 1 ≤ ω^4
  union : ((1+2*(M:ℝ)+((exponentCap K:ℝ)+2))*Real.log n) ≤ ω^4
  saving : K * overlapCost K l * lowerScale K c ≤ a

def against (T : Finset (Fin n)) (K L M c : ℕ) (ω p : ℝ) (G : Host n) : Prop :=
  ∀ W C o, goodShape W C K ω p → o ∈ W → ∀ X : Finset (Fin n), X.card*ω ≤ (n:ℝ) →
    ∀ U S, U.Nonempty → S.card ≤ M*U.card → denseArea (T \ S) K c →
      guarded W C o L G X U (T \ S)

theorem all_shapes (hp : 0 < p) (hu : p ≤ 1) (hs : RootScale n K L M c l ω a)
    (T : Finset (Fin n)) : typical n p 2 (against T K L M c ω p) := by
  let P := fun W C o G => goodShape W C K ω p → o ∈ W → ∀ X : Finset (Fin n),
    X.card*ω ≤ (n:ℝ) → ∀ U S, U.Nonempty → S.card ≤ M*U.card → denseArea (T \ S) K c →
      guarded W C o L G X U (T \ S)
  have hh (W C o) (_ : W.card ≤ K) (_ : C.card ≤ K) (_ : C ⊆ pairs n) :
      typical n p (1+(K+2*K+(K+1*K+2))) (P W C o) := by
    by_cases h : goodShape W C K ω p ∧ o ∈ W
    swap
    · exact typical.trivial fun _ hc ho => (h ⟨hc,ho⟩).elim
    have hr := rare_typical hp hu hs.rising h.1 h.2 hs.near hs.pos hs.moment
    have hd : typical n p (exponentCap K) (fun G => ∀ U S, U.Nonempty → S.card ≤ M*U.card →
        denseArea (T \ S) K c → enough W C o U (T \ S) p K c G) := by
      refine typical.dense hs.large hp.le hu hs.union ?_
      intro U S hU _
      by_cases ht : denseArea (T \ S) K c
      · simp only [ht,true_implies]
        exact low_any hp hu hs.rising hs.mult h.1 h.2 ht hU hs.thin hs.loss
      simp only [ht,false_implies,not_true_eq_false,mark_false (by simp : ¬False),coin_fixed]
      exact (Real.exp_pos _).le
    refine (typical.both hr hd hs.large hp.le hu).weaken hp.le hu ?_
    intro G hG _ _ X hx U S hU hS ht
    rw [←hs.square] at hx
    exact guarded_of_counts (Nat.zero_lt_of_lt o.isLt) hp hs.pos hs.mult h.1.1 hx hs.saving
      (hG.2 U S hU hS ht) (fun v hv r t => (hG.1 v r t hv).le)
  exact (typical.area hs.large hp.le hu K hh).weaken hp.le hu fun _ h W C o hg =>
    h W C o hg.1 hg.2.1 hg.2.2.2.1 hg

theorem all_reservoirs (hp : 0 < p) (hu : p ≤ 1) (hs : RootScale n K L M c l ω a)
    (Q : Finset (Finset (Fin n))) (hq : Q.card ≤ n) :
    typical n p 1 (fun G => ∀ T ∈ Q, against T K L M c ω p G) :=
  typical.all (k:=1) (lt_of_lt_of_le (by decide) hs.large) hp.le hu
    (by simpa using hq) (fun T _ => all_shapes hp hu hs T)

end
end Flagship.Containers.Routing.Universality.Pivot
