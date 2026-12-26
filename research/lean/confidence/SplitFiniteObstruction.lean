import SplitFiniteRealize
import SplitFiniteTest

/-!
# From an arbitrary counterexample to an unweighted obstruction on a bounded initial segment
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

theorem GridWitness.order_bound [Fintype I] (r : GridWitness U w f m k)
    (hk : 0 < k) (hn : (n:ℝ) = k * mass w U) :
    n < 2*(k*(m+1)-1) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hh := mul_lt_mul_of_pos_left r.small hp
  rw [←hn, mul_left_comm, mul_sub,mul_one_div,div_self hp.ne'] at hh
  have ht : n+2 < 2*(k*(m+1)) := by
    exact_mod_cast (show (n:ℝ)+2 < 2*(k*(m+1)) by linarith)
  omega

theorem GridWitness.obstruction [Fintype I] (r : GridWitness U w f m k)
    (g : OnGrid w k) (hk : 0 < k) :
    ∃ n < 2*(k*(m+1)-1), ∃ D : Finset (Finset (Fin n)), gridObstruction k m D := by
  obtain ⟨n,hn,p,hu,hp⟩ := g.uniformize U
  have h := r.dominating hk hu hp
  refine ⟨n,r.order_bound hk hn,_,r.copySet_size hk hp,?_,?_,?_⟩
  · intro X hX
    have hh := h.2.2.2 X hX
    have hh' : 0 < k*(m+1) := by positivity
    omega
  · intro X hX a ha
    refine (h.2.2.1 X hX a ha).trans (card_le_card ?_)
    intro b hb
    simp only [mem_filter] at hb ⊢
    exact ⟨hb.1,fun Y hY hYa hYb => h.2.1 Y hY a hYa b hYb hb.2⟩
  intro X hX Y hY hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hX
  obtain ⟨j,_,rfl⟩ := mem_image.mp hY
  exact r.distance hk hp (fun he => hne (congrArg _ he))

/-- The finite reduction, with a quadratic bound on ground size after
unweighting. Both bounds are independent of the input level and universe. -/
theorem Family.finite_obstruction (h : Family W w f T) (g : OnGrid w k)
    (hk : 0 < k) (ht : T < m+1) (hc : 2^m < J.card) :
    5 ≤ k ∧ ∃ l ≤ m, l ≤ 2*k-2 ∧ ∃ n < 2*(k*(l+1)-1),
      ∃ D : Finset (Finset (Fin n)), gridObstruction k l D := by
  obtain ⟨l,hl,hl',_,_,_,_,r⟩ := h.finite_failure g hk ht hc
  exact ⟨h.grid_failure_five g hk ht hc,l,hl,hl',r.obstruction g hk⟩

theorem Family.of_grid_test (h : Family W w f T) (g : OnGrid w k)
    (hk : 0 < k) (test : gridTest k) (ht : T < m+1) (J : Finset I) :
    J.card ≤ 2^m := by
  by_contra! hc
  obtain ⟨_,l,_,hl,n,hn,D,hh⟩ := h.finite_obstruction g hk ht hc
  exact test ⟨l,by omega⟩ ⟨n,hn⟩ D hh

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
