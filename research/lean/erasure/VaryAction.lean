import VaryRoom

/-!
# The variational functional for a rank step
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def eighth : ℝ := 1/8

theorem e_pos : 0 < eighth := by norm_num [eighth]
theorem e_lt : eighth < 1 := by norm_num [eighth]

variable [DecidableEq V]

def action (W : Finset V) (P p : ℝ) (K : Graph V) (f : Finset V → ℝ) :=
  ent W p f - 2*ent W (p*eighth) (proj W p eighth f) + 2*log (mass W (P/16) K)

structure Trial (W : Finset V) (P p : ℝ) (K : Graph V) (f : Finset V → ℝ) : Prop where
  times : Room P p
  ideal : IdealOn W K
  prob : Density W p f
  inside : Inside W K f

structure Chosen (W : Finset V) (P p : ℝ) (K : Graph V) (f : Finset V → ℝ)
    : Prop extends Trial W P p K f where
  least : ∀ ⦃G : Graph V⦄ ⦃g : Finset V → ℝ⦄, G ⊆ K → Trial W P p G g →
    action W P p K f ≤ action W P p G g

theorem Trial.lower (ht : Trial W P p K f) : ent W p f / 2 ≤ action W P p K f := by
  unfold action
  linarith [ent_proj (β:=eighth) ht.prob e_pos (le_refl _),
    ref_loss ht.times ht.prob ht.ideal ht.inside]

theorem Trial.nn (ht : Trial W P p K f) : 0 ≤ action W P p K f :=
  le_trans (div_nonneg (ent_nn ht.prob) (by norm_num)) ht.lower

theorem initial_trial (ht : Room P p) (hk : IdealOn W K) :
    Trial W P p K (ordinary W p K) ∧
    action W P p K (ordinary W p K) ≤ -log (mass W p K) := by
  obtain ⟨hf,hi⟩ := conditioned hk ht.hp ht.lt
  refine ⟨⟨ht,hk,hf,hi⟩,?_⟩
  have hn : 0 < P/16 := by linarith [ht.pos]
  have hu : P/16 < 1 := by linarith [ht.small]
  have hm : mass W (P/16) K ≤ 1 := by
    apply avg_mono hn.le hu.le
    intro X _
    unfold mark; split <;> norm_num
  unfold action
  rw [ent_ordinary hk ht.hp ht.lt]
  linarith [ent_nn (hf.proj e_pos e_lt),log_nonpos (mass_pos hk hn hu).le hm]

end
end Flagship.Containers.Routing.Erasure
