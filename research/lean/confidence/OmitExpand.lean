import OmitTransfer

/-!
# Keeping every vertex of a set and optimizing its boundary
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

theorem keep_bill (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (ha : A ⊆ living W f J) :
    2 * (mass w A - mass w (A \ f i)) ≤
      links H w A A +
        2 * ∑ u ∈ (living W f J \ A) \ f i, w u * min 1 (deg H A w u) := by
  let D := (living W f J \ A) \ f i
  let P := D.filter fun u => deg H A w u ≤ 1
  have hp : P ⊆ D := filter_subset _ _
  have hu : D ⊆ living W f J := sdiff_subset.trans sdiff_subset
  have hn : ∀ u ∈ P, u ∉ f i := fun u h => (mem_sdiff.mp (hp h)).2
  have hd : Disjoint P A :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_sdiff.mp (hp h)).1).2 h'
  have hz : links H w P P = 0 := by
    apply links_vanish
    intro a ha b hb he
    obtain ⟨c,hc,hf⟩ := touches.mp (ho i).2.2 _ he
    rcases mem_insert.mp hc with rfl|h
    · exact hn _ ha hf
    exact hn _ hb ((mem_singleton.mp h) ▸ hf)
  have hm : mass w (living W f J \ f i) = mass w (A \ f i) + mass w D := by
    have he : A \ f i ⊆ living W f J \ f i := sdiff_subset_sdiff_left _ ha
    have hd' : (living W f J \ f i) \ (A \ f i) = D := by
      ext a
      simp only [D,mem_sdiff]
      tauto
    unfold mass
    rw [←hd',sum_sdiff_eq_sub he]
    ring
  have hs : P ∪ A ⊆ living W f J :=
    union_subset (hp.trans hu) ha
  have hh := mixed_bill hw hr hc ho hi hs
  have hb : mass w (P ∪ A) = mass w P + mass w A := sum_union hd
  rw [links_union hd,hz,hm,hb] at hh
  rw [cross_charge H w A D]
  linarith only [hh]

theorem keep_balance (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hj : 0 < (J.card:ℝ)) (ha : A ⊆ living W f J) :
    2 * (mass w A - ∑ u ∈ A, freq f J u * w u) ≤ links H w A A +
      2 * ∑ u ∈ living W f J \ A, freq f J u * (w u * min 1 (deg H A w u)) := by
  have h := sum_le_sum (s:=J) fun i hi => keep_bill hw hr hc ho hi ha
  have he : (∑ i ∈ J, mass w (A \ f i)) =
      (J.card:ℝ) * ∑ u ∈ A, freq f J u * w u := sum_sdiff_freq f hj A w
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,←mul_sum,he,
    sum_sdiff_freq f hj _ (fun u => w u * min 1 (deg H A w u)),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_sub,
    mul_left_comm 2,mul_left_comm 2,←mul_add] at h
  exact le_of_mul_le_mul_left h hj

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
