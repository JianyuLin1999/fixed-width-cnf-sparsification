import SplitUnit

/-!
# All cross pairs in a full split must be edges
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

variable {u₀ : V}

theorem Half.pair (hp : Half W w f m P S D) (hq : Half W w f m Q D S)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : v₀ ∈ S) (hd : u₀ ∈ D) :
    ({v₀,u₀} : Finset V) ∈ H := by
  obtain ⟨i,hi⟩ := hp.ne
  by_contra hn
  have he : Hits (singles (D.erase u₀)) (branch H (f i) v₀) := by
    apply touches.mpr
    intro F hf
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
    obtain ⟨hE,hE'⟩ := mem_filter.mp hE
    have hv : v₀ ∈ E := (mem_inter.mp
      (show v₀ ∈ E ∩ f i from hE'.symm ▸ mem_singleton_self _)).1
    obtain ⟨v,hv',hne,rfl⟩ := hq.partner hr ho hE hv hs
    refine ⟨v,mem_erase.mpr ⟨hne,by simp⟩,mem_erase.mpr ⟨?_,hv'⟩⟩
    exact fun hh => hn (hh ▸ hE)
  have hl := (ho i).link hc hw (hp.inside hi hs) _ he
  have ht := hq.mass_one
  unfold mass at ht
  rw [sites_price,sum_erase_eq_sub hd,ht] at hl
  linarith [hw u₀]

theorem Half.outside_eq (hp : Half W w f m P S D)
    (hr : ranked H W 2) (ho : ∀ i, Pure H W w T (f i)) :
    outside H (S ∪ D) = outside H S := by
  ext E
  unfold outside
  rw [mem_filter,mem_filter,disjoint_union_right]
  refine and_congr_right fun he => and_iff_left_of_imp fun hd => ?_
  refine disjoint_left.mpr fun v hv hdv => ?_
  obtain ⟨u,hu,_,heq⟩ := hp.partner hr ho he hv hdv
  exact disjoint_left.mp hd (show u ∈ E by rw [heq];simp) hu

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
