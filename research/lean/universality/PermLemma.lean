import PermClash

/-!
# The injection lemma with explicit local charges
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {ι V : Type*} [Fintype V] [DecidableEq V] {W S T : Finset V} {f g : V → Fin m} {v : V}
variable {O : Finset (V → Fin m)} {A : ι → Finset V} {Y : ι → V → Fin m} {I J : Finset ι}

theorem space_exists (h : W.card = m) (hm : 0 < m) : (space W m).Nonempty := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card W = m by simpa using h)
  let f : V → Fin m := fun v => if hv : v ∈ W then e ⟨v,hv⟩ else ⟨0,hm⟩
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro v hv w hw he
  change v ∈ W at hv
  change w ∈ W at hw
  simpa [f,hv,hw] using he

theorem permutation_lll (hm : 0 < m) (hw : W.card = m)
    (hh : ∀ i ∈ I, (A i).Nonempty ∧ A i ⊆ W) (hl : Light A Y I) :
    ∃ f : V → Fin m, Set.InjOn f W ∧ ∀ i ∈ I, ¬fixedAt (A i) (Y i) f := by
  have hx : ∀ i ∈ I, 0 ≤ charge A m i ∧ charge A m i ≤ 1/2 := by
    intro i hi
    obtain ⟨v,hv⟩ := (hh i hi).1
    refine ⟨charge_nn ..,le_trans ?_ (by norm_num : (1:ℝ)/8 ≤ 1/2)⟩
    have hu := hl.1 v
    rw [←sum_filter] at hu
    exact (single_le_sum (fun j _ => charge_nn A m j) (mem_filter.mpr ⟨hi,hv⟩)).trans hu
  have ht : locally (space W m) (pin A Y) (charge A m) I := by
    intro S hs i hi _
    have hw' := (hh i hi).2
    refine ⟨S.filter (away A Y i),filter_subset _ _,?_⟩
    refine fee_bound hm ((card_le_card hw').trans_eq hw) (clash hl hs i) ?_
    exact pin_avoid hw' fun j hj =>
      ⟨(hh j (hs (mem_filter.mp hj).1)).2,(mem_filter.mp hj).2⟩
  obtain ⟨f,hf,hg⟩ := finite_lll (space_exists hw hm) hx ht
  exact ⟨f,(mem_filter.mp hf).2,hg⟩

end
end Flagship.Containers.Routing.Universality.Pivot
