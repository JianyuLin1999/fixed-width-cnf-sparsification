import KeepSize

/-!
# Stars at a prescribed total mass on a prescribed number of vertices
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

def sized (n : ℕ) (d t : ℝ) : Set ℝ :=
  {r | ∃ (H : Graph ℕ) (W : Finset ℕ) (z : ℕ → ℝ),
      Based H W ∧ (∀ E ∈ H, E.card = 2) ∧ W.card = n+1 ∧
      (∀ v, 0 < z v) ∧ charge (fun v => z v * d) W = t ∧
      0 < cubic H W z (fun _ => d) (fun _ => 1) ∧
      gap H W z (fun _ => d) (fun _ => 1) / cubic H W z (fun _ => d) (fun _ => 1) = r}

theorem near_star (hn : 2 ≤ n) (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 < a) (hat : a < t) :
    finiteRatio n a ∈ sized n d t := by
  have hn' : 0 < n := by omega
  let z : ℕ → ℝ := fun v => if v = n then (t-a)/d else a/n/d
  have hz (v : ℕ) : 0 < z v := by
    dsimp [z]
    split
    · exact div_pos (sub_pos.mpr hat) hd
    positivity
  have hq (v : ℕ) (hv : v ∈ range n) : z v * d = a/n := by
    simp [z,(mem_range.mp hv).ne,div_mul_cancel₀ _ hd.ne']
  have hu := notMem_range_self (n:=n)
  have hc : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  obtain ⟨hb,hr⟩ := spokes_rank hu
  have hp := mul_pos (hz n) hd
  refine ⟨_,_,z,hb,hr,by rw [card_insert_of_notMem hu,card_range],hz,?_,?_,?_⟩
  · rw [charge,sum_insert hu,sum_congr rfl hq,sum_const,nsmul_eq_mul,card_range,
      mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    simp [z,div_mul_cancel₀ _ hd.ne']
  · rw [leaf_cubic hu hq,card_range,model]
    positivity
  rw [leaf_gap hu (fun v => (hz v).le) hq hd hd',leaf_cubic hu hq,card_range,
    mul_div_mul_left _ _ hp.ne',finiteRatio]

open Filter Topology

theorem finite_supremum (hn : 2 ≤ n) (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1) :
    IsLUB (sized n d t) (finiteRatio n t) := by
  constructor
  · rintro x ⟨H,W,z,hb,_,hs,hz,hT,hc,rfl⟩
    exact (div_le_iff₀ hc).mpr (finite_upper hb (fun v => (hz v).le) (fun _ => ⟨hd.le,hd'⟩)
      (fun _ => zero_le_one) hs.le hT.le ht hn)
  intro x hx
  have hn' : 0 < n := by omega
  have hc : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have h : ContinuousAt (finiteRatio n) t := by
    unfold finiteRatio model
    fun_prop (disch := positivity)
  apply le_of_tendsto (h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio t)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with a ha ha'
  exact hx (near_star hn hd hd' ha' ha)

end
end Flagship.Containers.Routing.Persistence
