import EdgeSamples

/-!
# Deleting one or two vertices in a link
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Filter
open scoped Classical Topology
noncomputable section
variable {n i j p t : ℕ} {H R : Graph n 2} {X Y E Z : Point n} {x y : ℝ}

def family (H : Graph n 2) (X : Point n) (R : Graph n 2) (t : ℕ) (x : ℝ) :=
  (grows H X t).filter fun Y => density R Y ≤ x

def through (A : Finset (Point n)) (E : Point n) := A.filter fun Y => E ⊆ Y

theorem choose_drop (ht : 6 ≤ t) (hp : p ≤ 2) :
    (t.choose 2:ℝ) ≤ 4*(↑((t-p).choose 2):ℝ) := by
  have he := twice_choose (t-p)
  rw [Nat.cast_sub (by omega)] at he
  have ht' : (6:ℝ) ≤ t := by exact_mod_cast ht
  have hp' : (p:ℝ) ≤ 2 := by exact_mod_cast hp
  have hs := mul_le_mul (show (t:ℝ)-2 ≤ t-p by linarith)
    (show (t:ℝ)-3 ≤ t-p-1 by linarith) (by linarith) (by linarith)
  nlinarith [twice_choose t]

theorem residual (h : Y ∈ grows H X t) (he : E ⊆ Y) (hp : E.card = p) :
    E ∈ grows H X p ∧ Y \ E ∈ grows H (X ∪ E) (t-p) := by
  have hh : p ≤ t := by simpa [hp,(mem_grows.mp h).1] using card_le_card he
  apply (grows_split _ _ _ _ _ _).mpr
  exact ⟨disjoint_sdiff,hp,by rw [union_sdiff_of_subset he,Nat.add_sub_of_le hh]; exact h⟩

theorem remove_density (hZ : Z ⊆ Y) (hu : Z ⊆ X)
    (hY : Y.card = t) (hZ' : Z.card = t-p)
    (ht : 6 ≤ t) (hp : p ≤ 2) (hx : 0 ≤ x) (hd : density R Y ≤ x) :
    density (R ∩ edges n 2 X) Z ≤ 4*x := by
  have hc : 0 < (Y.card.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc' : 0 < (Z.card.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hs : edges n 2 Z \ (R ∩ edges n 2 X) ⊆ edges n 2 Y \ R := by
    intro e he
    obtain ⟨he,hm⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨edges_mono hZ he,fun hh => hm (mem_inter.mpr ⟨hh,edges_mono hu he⟩)⟩
  rw [density,div_le_iff₀ hc] at hd
  rw [density,div_le_iff₀ hc']
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply hd.trans
  rw [hY,hZ',mul_comm 4 x,mul_assoc]
  exact mul_le_mul_of_nonneg_left (choose_drop ht hp) hx

theorem cut (ht : 6 ≤ t) (hp : p ≤ 2) (he : E.card = p)
    (hx : 0 ≤ x) (hxy : 4*x ≤ y)
    (h : Y ∈ through (family H X R t x) E) :
    E ∈ grows H X p ∧ Y \ E ∈ family H (X ∪ E) (R ∩ pairRow H E) (t-p) y := by
  obtain ⟨hh,hu⟩ := mem_filter.mp h
  obtain ⟨hg,hd⟩ := mem_filter.mp hh
  obtain ⟨h₁,h₂⟩ := residual hg hu he
  refine ⟨h₁,mem_filter.mpr ⟨h₂,?_⟩⟩
  have hn : Y \ E ⊆ nexts H E := (grows_sub h₂).trans (nexts_anti subset_union_right)
  exact (remove_density sdiff_subset hn (mem_grows.mp hg).1 (mem_grows.mp h₂).1 ht hp hx hd).trans hxy

theorem through_card (ht : 6 ≤ t) (hp : p ≤ 2) (he : E.card = p)
    (hx : 0 ≤ x) (hxy : 4*x ≤ y) :
    (through (family H X R t x) E).card ≤
      (family H (X ∪ E) (R ∩ pairRow H E) (t-p) y).card := by
  apply card_le_card_of_injOn (fun Y => Y \ E) (fun _ h => (cut ht hp he hx hxy h).2)
  intro Y hY Z hZ h
  have hy : E ⊆ Y := (mem_filter.mp hY).2
  have hz : E ⊆ Z := (mem_filter.mp hZ).2
  change Y \ E = Z \ E at h
  rw [← union_sdiff_of_subset hy,← union_sdiff_of_subset hz,h]

theorem through_bound (ht : 6 ≤ t) (hp : p ≤ 2) (he : E.card = p)
    (hx : 0 ≤ x) (hxy : 4*x ≤ y) (hX : X ∈ layer i H)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ Z ∈ layer (i+p) H,
      ((family H Z (R ∩ pairRow H E) (t-p) y).card:ℝ) ≤ D) :
    ((through (family H X R t x) E).card:ℝ) ≤ D := by
  by_cases hn : (through (family H X R t x) E).Nonempty
  · obtain ⟨Y,hY⟩ := hn
    have ha := (cut ht hp he hx hxy hY).1
    exact (Nat.cast_le.mpr (through_card ht hp he hx hxy)).trans (h _ (grow_union hX ha))
  rwa [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]

end
end Typical.Links
