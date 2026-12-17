import AnchorPrice

/-!
# Quantitative simultaneous pre-embedding at spanning order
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

structure EmbeddingScale (n Δ K L D M l : ℕ) (ω a : ℝ) : Prop where
  roots : RootScale n K L M (4*L) l ω a
  copies : 0 < L
  amount : 8*L*(K+1) ≤ n
  capacity : (8:ℝ)*L*((K:ℝ)+1) ≤ ω
  power : (n:ℝ) ≤ ω^L
  rise : 1 < ω
  size : zoneBound Δ L ≤ K
  range : 4*L*K ≤ D
  far : 0 < D
  localSize : (2:ℝ)*K ≤ ω
  slack : (K:ℝ)*expansion Δ L K D < ω
  shrink : ((K:ℝ)+1)*ω ≤ M
  reserve : anchorMargin Δ ≤ ω

theorem EmbeddingScale.small (h : EmbeddingScale n Δ K L D M l ω a)
    (hx : X.card*ω ≤ (n:ℝ)) :
    X.card*K*expansion Δ L K D < n ∧ 2*(X.card*K) ≤ n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.roots.large)
  constructor
  · by_cases he : X.card = 0
    · simp [he];exact_mod_cast hn
    have ht := (mul_lt_mul_of_pos_left h.slack (by positivity : 0 < (X.card:ℝ))).trans_le hx
    rw [←mul_assoc] at ht
    exact_mod_cast ht
  have ht := (mul_le_mul_of_nonneg_left h.localSize (Nat.cast_nonneg X.card)).trans hx
  rw [mul_left_comm] at ht
  exact_mod_cast ht

theorem EmbeddingScale.prepared {Q' : Host n} (h : EmbeddingScale n Δ K L D M l ω a)
    (hp : 0 < p) (hu : p ≤ 1) (hh : H ⊆ pairs n) (hd : Deg H Δ)
    (hs : Sufficient H ω p) (hq : Q'.card = L)
    (ht : Set.PairwiseDisjoint (Q' : Set (Finset (Fin n))) id)
    (hr : ∀ X : Finset (Fin n), X.card * ω ≤ (n:ℝ) → ∀ T ∈ Q', spacious T X K (4*L))
    (hg : ∀ T ∈ Q', against T K L M (4*L) ω p G) :
    preparedImages H G ω p := by
  intro X hx
  obtain ⟨h₁,h₂⟩ := h.small hx
  have hr' : ReadyPatches H X Δ K L D M ω p :=
    ⟨h.roots.large,h.rise,h.power,hh,hd,hs,hp,hu,h.size,hx,h₁,h.shrink⟩
  obtain ⟨W,hw,he⟩ := hr'.pinned ht hg (hr _ hx) hq h.range h.far
  exact ⟨W,(Nat.mul_le_mul_left _ hw).trans h₂,he⟩

theorem finite_preparation (h : EmbeddingScale n Δ K L D M l ω a)
    (hp : 0 < p) (hu : p ≤ 1) : prepError n Δ ω p ≤ 1/(n:ℝ) := by
  obtain ⟨Q,hq,ht,hr⟩ := stock h.copies h.amount h.capacity
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.roots.large
  have hh : Q.card ≤ n := by rw [hq];nlinarith [h.amount]
  have he := all_reservoirs hp hu h.roots Q hh
  unfold typical at he
  rw [pow_one] at he
  refine le_trans (coin_mono hp.le hu ?_) he
  intro G _
  unfold defect
  split
  · exact mark_nonneg _
  rename_i hb
  refine le_of_eq (mark_true (fun hg => hb ?_)).symm
  intro H hH
  obtain ⟨hh,hd,hs⟩ := mem_filter.mp hH
  exact prepared_price hn hp h.rise.le h.reserve (mem_powerset.mp hh) hd hs
    (h.prepared hp hu (mem_powerset.mp hh) hd hs hq ht hr hg)

end
end Flagship.Containers.Routing.Universality.Pivot
