import KeepTwo
import KeepStarLimit

/-!
# All possible ratios at fixed rank, maximum deletion probability and total mass
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def ratios (k : ℕ) (d t : ℝ) : Set ℝ :=
  {r | ∃ (H : Graph ℕ) (W : Finset ℕ) (z p w : ℕ → ℝ),
      Based H W ∧ (∀ E ∈ H, E.card ≤ k+1) ∧
      (∀ v, 0 ≤ z v) ∧ Valid p ∧ (∀ v, p v ≤ d) ∧ (∀ v, 0 ≤ w v) ∧
      charge (fun v => z v * p v) W = t ∧ 0 < cubic H W z p w ∧
      gap H W z p w / cubic H W z p w = r}

theorem endpoints (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) (hx : x ∈ ratios k d t) :
    discount d k ^ 2 ≤ x ∧ x ≤ envelope t := by
  obtain ⟨H,W,z,p,w,hb,hr,hz,hp,hm,hw,hT,hc,rfl⟩ := hx
  refine ⟨(le_div_iff₀ hc).mpr (boxed_lower hb hr hz hp hw hm hd hd'),(div_le_iff₀ hc).mpr ?_⟩
  rw [mul_comm]
  exact total_upper hb hz hp hw hT ht

theorem star_mem (hk : 0 < k) (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) (hn : 2 ≤ n) :
    ratio t n ∈ ratios k d t := by
  have hx : 0 < share t n := by unfold share; positivity
  obtain ⟨hb,hr⟩ := spokes_rank (notMem_range_self (n:=n))
  refine ⟨_,_,fun _ => share t n/d,fun _ => d,fun _ => 1,hb,
    fun E he => by rw [hr E he]; omega,fun _ => by positivity,fun _ => ⟨hd.le,hd'⟩,
    fun _ => le_rfl,fun _ => zero_le_one,?_,?_,?_⟩
  · simp only [charge,div_mul_cancel₀ _ hd.ne',sum_const,nsmul_eq_mul,
      card_insert_of_notMem notMem_range_self,card_range,Nat.cast_add,Nat.cast_one]
    exact share_total t n
  · rw [star_cubic notMem_range_self _ hd,card_range]
    have h : 0 < (n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hn
    positivity
  simpa only [card_range] using star_ratio (notMem_range_self (n:=n)) ht hd hd'

theorem supremum (hk : 0 < k) (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) :
    IsLUB (ratios k d t) (envelope t) := by
  refine ⟨fun _ h => (endpoints ht hd hd' h).2,fun x hx => le_of_tendsto (star_limit ht) ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact hx (star_mem hk ht hd hd' hn)

end
end Flagship.Containers.Routing.Persistence
