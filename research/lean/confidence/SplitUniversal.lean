import SplitAllGrid
import SplitFour

/-!
# Unboundedly many successful finite tests suffice for all real weights
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def CofinalTests : Prop := ∀ n : ℕ, ∃ k : ℕ, n < k ∧ gridTest k

def RealAssertion : Prop :=
  ∀ {V I : Type} [DecidableEq V] {W : Finset V} {w : V → ℝ} {f : I → Finset V}
    {T : ℝ} {m : ℕ}, Family W w f T → T < m+1 → ∀ J : Finset I, J.card ≤ 2^m

theorem Family.finite_ceiling [Fintype I] (h : Family W w f T)
    (hk : 0 < k) (test : gridTest k)
    (ht : ((univ.biUnion f).card:ℝ) < k*((m:ℝ)+1-T)) (J : Finset I) :
    J.card ≤ 2^m := by
  refine (h.rounded_family hk).of_grid_test (rounded_grid hk w) hk test ?_ J
  rw [add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ (by positivity),mul_comm]
  exact ht

theorem Family.of_cofinal (h : Family W w f T) (test : CofinalTests)
    (ht : T < m+1) (J : Finset I) : J.card ≤ 2^m := by
  let g : ↥J → Finset V := fun i => f i.val
  obtain ⟨n,hn⟩ := exists_nat_gt (((univ.biUnion g).card:ℝ)/(m+1-T))
  obtain ⟨k,hk,hg⟩ := test n
  have he := (div_lt_iff₀ (sub_pos.mpr ht)).mp
    (hn.trans (show (n:ℝ) < k by exact_mod_cast hk))
  simpa using (h.restrict_to J).finite_ceiling (Nat.zero_lt_of_lt hk) hg he univ

theorem cofinal_iff : CofinalTests ↔ RealAssertion := by
  constructor
  · intro test V I inst W w f T m h ht
    exact h.of_cofinal test ht
  intro h n
  refine ⟨n+1,Nat.lt_succ_self _,(gridTest_iff_assertion (Nat.succ_pos n)).mpr ?_⟩
  intro V I inst W w f T m hf _ ht
  exact h hf ht

theorem cofinal_iff_simple : CofinalTests ↔ ∀ k, 0 < k → SimpleDISAssertion k := by
  constructor
  · intro test k hk
    apply GridAssertion.simple hk
    intro V I inst W w f T m h _ ht
    exact h.of_cofinal test ht
  intro h n
  exact ⟨n+1,Nat.lt_succ_self _,(gridTest_iff_simple (Nat.succ_pos n)).mpr
    (h _ (Nat.succ_pos n))⟩

theorem graph_of_cofinal (test : CofinalTests) (hm : (m:ℝ) ≤ T) (ht : T < m+1) :
    index 2 T = 2^m := by
  have hT := (Nat.cast_nonneg m).trans hm
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system (realize (r:=2) (by decide) hT)
  refine le_antisymm ?_ (powers (by decide) hm)
  simpa using (of_optima hw hr hc hi ho).of_cofinal test ht univ

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
