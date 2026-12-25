import SpectrumGraph

/-!
# Removing a common set from graph optima
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
theorem reduce_pure (hp : Pure H W w T B) (hs : S ⊆ B) :
    Pure (outside H S) (W \ S) w (T - mass w S) (B \ S) := by
  refine ⟨sdiff_subset_sdiff hp.1 Subset.rfl,?_,touches.mpr ?_⟩
  · rw [mass,←hp.2.1]
    exact eq_sub_of_add_eq (sum_sdiff hs)
  intro E he
  obtain ⟨he,hd⟩ := mem_filter.mp he
  obtain ⟨v,hv,hv'⟩ := (touches.mp hp.2.2) E he
  exact ⟨v,hv,mem_sdiff.mpr ⟨hv',fun h => disjoint_left.mp hd hv h⟩⟩

theorem reduce_family (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    {g : Fin (n+1) → Finset V} (hi : Injective g)
    (hp : ∀ i, Pure H W w T (g i)) (hs : ∀ i, S ⊆ g i) :
    Feasible 2 (T-mass w S) (n+1) := by
  refine of_family hw (outside_rank hr S) (outside_budget hw hc S) (f:=fun i => g i \ S)
    ?_ (fun i => reduce_pure (hp i) (hs i))
  intro i j he
  apply hi
  have hh := congrArg (fun U : Finset V => U ∪ S) he
  simpa only [sdiff_union_of_subset (hs _)] using hh

structure System (H : Graph V) (W : Finset V) (w : V → ℝ) (T : ℝ)
    (f : Fin 9 → Finset V) : Prop where
  pos : ∀ v, 0 < w v
  rank : ranked H W 2
  budget : Costly H w T
  inj : Injective f
  opt : ∀ i, Pure H W w T (f i)
  small : T < 4

theorem System.rename (h : System H W w T f) (e : Equiv.Perm (Fin 9)) :
    System H W w T (f ∘ e) :=
  ⟨h.pos,h.rank,h.budget,h.inj.comp e.injective,fun i => h.opt (e i),h.small⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
