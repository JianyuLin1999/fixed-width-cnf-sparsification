import JointMass
import JointRefs

/-!
# Price lost by the set of all references that keep a group together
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

theorem joint_pool (hs : P ⊆ J) :
    living W f P ⊆ pool W f J (jointRefs W f J P) := by
  intro v hv
  have h := living_mem (living_sub hs hv)
  exact mem_sdiff.mpr ⟨mem_core.mpr ⟨h.1,fun _ hi => (mem_jointRefs.mp hi).2 hv⟩,h.2⟩

theorem Family.joint_drop (a : Family W w f T) (hs : P ⊆ J) :
    left W w f T (jointRefs W f J P) + mass w (living W f P) ≤ left W w f T J := by
  have he : mass w (living W f P) ≤ extra W w f J (jointRefs W f J P) :=
    a.mono (joint_pool hs)
  unfold left
  linarith only [he,extra_add (w:=w) (W:=W) (f:=f)
    (show jointRefs W f J P ⊆ J from filter_subset _ _)]

theorem Failure.joint_refs (a : Failure W w f T J m) (hs : P ⊆ J)
    (hk : 0 < k) (he : (k:ℝ) ≤ mass w (living W f P)) :
    2^k * (jointRefs W f J P).card < J.card := by
  rcases (jointRefs W f J P).eq_empty_or_nonempty with hh|hh
  · rw [hh,card_empty,mul_zero]
    exact_mod_cast a.labels
  exact a.prior hk (filter_subset _ _) hh (by linarith only [a.fam.joint_drop hs,he])

theorem Failure.joint_product (a : Failure W w f T J m)
    (ho : ∀ i, Pure H W w T (f i)) (hs : P ⊆ J) (hp : 1 < P.card) :
    2 * (2 ^ ⌊left W w f T P⌋₊) * (jointRefs W f J P).card < J.card := by
  rw [mul_comm 2,←pow_succ]
  refine a.joint_refs hs (Nat.succ_pos _) ?_
  rw [Nat.cast_succ]
  linarith only [a.fam.joint_mass ho hp,
    Nat.floor_le (a.fam.remaining (card_pos.mp (by omega : 0 < P.card)))]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
