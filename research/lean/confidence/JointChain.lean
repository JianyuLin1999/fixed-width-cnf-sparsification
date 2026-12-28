import JointAtom

/-!
# Nested neighborhoods in the exchange of two independent sets
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V]
variable {H : Graph V} {W A U B : Finset V} {x y : V}

/-- No five distinct vertices in W induce a path in the indicated order.
Only edges between distinct vertices enter this condition. -/
def P5Free (H : Graph V) (W : Finset V) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, ∀ e ∈ W,
    [a,b,c,d,e].Nodup →
    ({a,b} : Finset V) ∈ H → ({b,c} : Finset V) ∈ H →
    ({c,d} : Finset V) ∈ H → ({d,e} : Finset V) ∈ H →
    ({a,c} : Finset V) ∉ H → ({a,d} : Finset V) ∉ H →
    ({a,e} : Finset V) ∉ H → ({b,d} : Finset V) ∉ H →
    ({b,e} : Finset V) ∉ H → ({c,e} : Finset V) ∉ H → False

variable {w : V → ℝ}

/-- An induced path cannot have both its first and middle vertices below one.
The path may be read in either direction. -/
def LightPathFree (H : Graph V) (W : Finset V) (w : V → ℝ) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, ∀ e ∈ W,
    w a < 1 → w c < 1 → [a,b,c,d,e].Nodup →
    ({a,b} : Finset V) ∈ H → ({b,c} : Finset V) ∈ H →
    ({c,d} : Finset V) ∈ H → ({d,e} : Finset V) ∈ H →
    ({a,c} : Finset V) ∉ H → ({a,d} : Finset V) ∉ H →
    ({a,e} : Finset V) ∉ H → ({b,d} : Finset V) ∉ H →
    ({b,e} : Finset V) ∉ H → ({c,e} : Finset V) ∉ H → False

theorem P5Free.light (h : P5Free H W) (w : V → ℝ) : LightPathFree H W w :=
  fun a ha b hb c hc d hd e he _ _ => h a ha b hb c hc d hd e he

/-- Two intersecting incomparable neighborhoods would supply the first,
middle and last vertices of an induced path on five vertices. -/
theorem LightPathFree.chain (h : LightPathFree H W w) (ha : A ⊆ W) (hi : U ⊆ W)
    (hd : Disjoint A U)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ({x,y} : Finset V) ∉ H)
    (hU : ∀ x ∈ U, ∀ y ∈ U, ({x,y} : Finset V) ∉ H)
    (hx : x ∈ A) (hy : y ∈ A)
    (hl : ∀ a ∈ adj H U x, w a < 1) :
    Disjoint (adj H U x) (adj H U y) ∨ adj H U x ⊆ adj H U y ∨ adj H U y ⊆ adj H U x := by
  by_contra! hn
  obtain ⟨hn,hxy,hyx⟩ := hn
  obtain ⟨c,hxc,hyc⟩ := not_disjoint_iff.mp hn
  obtain ⟨a,hxa,hya⟩ := not_subset.mp hxy
  obtain ⟨e,hye,hxe⟩ := not_subset.mp hyx
  have ha' := (adj_mem.mp hxa).1
  have hc' := (adj_mem.mp hxc).1
  have he' := (adj_mem.mp hye).1
  have diff {u v : V} (hu : u ∈ A) (hv : v ∈ U) : u ≠ v :=
    fun h => disjoint_left.mp hd hu (h.symm ▸ hv)
  have hne : x ≠ y := by rintro rfl; exact hya hxa
  have hac : a ≠ c := fun h => hya (h.symm ▸ hyc)
  have hae : a ≠ e := fun h => hya (h.symm ▸ hye)
  have hce : c ≠ e := fun h => hxe (h ▸ hxc)
  have hs : [a,x,c,y,e].Nodup := by
    simp [hne,hac,hae,hce,(diff hx ha').symm,(diff hy ha').symm,
      diff hx hc',diff hx he',(diff hy hc').symm,diff hy he']
  refine h a (hi ha') x (ha hx) c (hi hc') y (ha hy) e (hi he') (hl a hxa) (hl c hxc) hs ?_
    (adj_mem.mp hxc).2 ?_ (adj_mem.mp hye).2 (hU _ ha' _ hc') ?_
    (hU _ ha' _ he') (hA _ hx _ hy) ?_ (hU _ hc' _ he')
  · rw [pair_comm]; exact (adj_mem.mp hxa).2
  · rw [pair_comm]; exact (adj_mem.mp hyc).2
  · rw [pair_comm]; exact fun he => hya (adj_mem.mpr ⟨ha',he⟩)
  exact fun he => hxe (adj_mem.mpr ⟨he',he⟩)

/-- Below a nonempty neighborhood of light vertices there is a nonempty
neighborhood whose elements have identical rows on the other shore. -/
theorem LightPathFree.witness (h : LightPathFree H W w)
    (ha : A ⊆ W) (hi : U ⊆ W) (hd : Disjoint A U)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ({x,y} : Finset V) ∉ H)
    (hU : ∀ x ∈ U, ∀ y ∈ U, ({x,y} : Finset V) ∉ H)
    (hx : x ∈ A) (hn : (adj H U x).Nonempty)
    (hl : ∀ a ∈ adj H U x, w a < 1) :
    ∃ a ∈ adj H U x, ∃ p ∈ adj H A a,
      ∀ b ∈ adj H U p, adj H A b = adj H A a := by
  let K := A.filter fun p => (adj H U p).Nonempty ∧ adj H U p ⊆ adj H U x
  have hk : K.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hn,Subset.rfl⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image _ (fun p => (adj H U p).card) hk
  obtain ⟨hp,⟨a,ha'⟩,hs⟩ := mem_filter.mp hp
  have sub (c) (hc : c ∈ adj H U p) (b) (hb : b ∈ adj H U p) : adj H A b ⊆ adj H A c := by
    intro q hq
    obtain ⟨hq,he⟩ := adj_mem.mp hq
    have hq' : b ∈ adj H U q := adj_mem.mpr ⟨(adj_mem.mp hb).1,by rwa [pair_comm]⟩
    have hh : adj H U p ⊆ adj H U q := by
      rcases h.chain ha hi hd hA hU hp hq (fun a hu => hl a (hs hu)) with h|h|h
      · exact False.elim (disjoint_left.mp h hb hq')
      · exact h
      exact (eq_of_subset_of_card_le h (hm q (mem_filter.mpr
        ⟨hq,⟨b,hq'⟩,h.trans hs⟩))).symm.subset
    exact adj_mem.mpr ⟨hq,by rw [pair_comm];exact (adj_mem.mp (hh hc)).2⟩
  refine ⟨a,hs ha',p,adj_mem.mpr ⟨hp,by rw [pair_comm];exact (adj_mem.mp ha').2⟩,?_⟩
  intro b hb
  exact Subset.antisymm (sub a ha' b hb) (sub b hb a ha')

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
