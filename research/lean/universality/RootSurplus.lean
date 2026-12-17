import RootCost

/-!
# Size and connectivity consequences of the density surplus
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

theorem surplus (hs : Sufficient H ω p) (hn : 2 ≤ n)
    (hw : 1 ≤ ω) (hp : 0 < p) (hf : F ⊆ H) (ht : vertices F ⊆ T) :
    ω^F.card ≤ shapeMass T F (p/ω^7) ∧ (T.Nonempty → 1 < shapeMass T F (p/ω^7)) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  by_cases h : F.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,shapeMass,card_empty,pow_zero,pow_zero,mul_one]
    exact ⟨one_le_pow₀ hn'.le,fun ht => one_lt_pow₀ hn' (card_pos.mpr ht).ne'⟩
  have h₀ := hs F hf h
  have h₁ : (n:ℝ)*ω^F.card ≤ shapeMass T F (p/ω^7) := by
    have hω : 0 < ω := by linarith
    rw [shapeMass,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),
      mul_assoc,←mul_pow,show ω*ω^7=ω^8 by ring]
    exact h₀.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn'.le (card_le_card ht))
      (by positivity))
  have h₂ : ω^F.card < shapeMass T F (p/ω^7) :=
    (lt_mul_of_one_lt_left (lt_of_lt_of_le (by norm_num) (one_le_pow₀ hw)) hn').trans_le h₁
  exact ⟨h₂.le,fun _ => (one_le_pow₀ hw).trans_lt h₂⟩

theorem tightZone.no_split (ht : tightZone H ω p S W) (hn : 2 ≤ n)
    (hs : Sufficient H ω p) (hw : 1 ≤ ω) (hp : 0 < p)
    (hx : S ⊆ X) (hy : X ⊆ W)
    (hz : ∀ v ∈ X, ∀ y ∈ stepSet (innerEdges H W) v, y ∈ X) :
    W = X := by
  by_contra h
  have hn' : 0 < n := by omega
  have hw' : 0 < ω := by linarith
  have hm := ht.2 X hx
  rw [potential_mul hy] at hm
  have ha : vertices (innerEdges H W \ innerEdges H X) ⊆ W \ X := by
    intro y h'
    obtain ⟨E,he,hy'⟩ := mem_biUnion.mp h'
    obtain ⟨hf,hg⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨(mem_filter.mp hf).2 hy',fun hi => hg ?_⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hf).1,fun z hz' =>
      hz y hi z (mem_step.mpr (.inr ⟨E,hf,hy',hz'⟩))⟩
  have hb := (surplus hs hn hw hp (sdiff_subset.trans (inner_sub H W)) ha).2
    (sdiff_nonempty.mpr (fun h' => h (Subset.antisymm h' hy)))
  have hh : 0 < potential H ω p X := shapeMass_pos hn' (by positivity) _ _
  exact (not_lt_of_ge hm) (lt_mul_of_one_lt_right hh hb)

theorem tightZone.edges (ht : tightZone H ω p S W) (hn : 2 ≤ n)
    (hs : Sufficient H ω p) (hu : 1 < ω) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : (n:ℝ) ≤ ω^L) : (innerEdges H W).card ≤ L*S.card := by
  have hw : 0 < ω := by linarith
  have h₀ := (surplus hs hn hu.le hp (inner_sub H W) (inner_on H W)).1
  have h₁ : potential H ω p S ≤ (n:ℝ)^S.card :=
    mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity : 0 ≤ p / ω^7)
        (div_le_one_of_le₀ (hp'.trans (one_le_pow₀ hu.le)) (by positivity)))
  have h₂ := (h₀.trans (ht.2 S Subset.rfl)).trans
    (h₁.trans (pow_le_pow_left₀ (by positivity) hl _))
  rw [←pow_mul] at h₂
  exact le_of_not_gt (fun h => not_lt_of_ge h₂ (pow_lt_pow_right₀ hu h))

end
end Flagship.Containers.Routing.Universality.Pivot
