import RootDensity

/-!
# High moments for restrictions at a distant vertex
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

def through (W : Finset (Fin n)) (o v r t : Fin n) :=
  (places W o {r} univ).filter (fun f => f v = t)

def atPair (W : Finset (Fin n)) (C : Host n) (p a : ℝ) (K l : ℕ) :=
  a * (overlapCost K l * shapeMass W C p / (n:ℝ)^2)

theorem atPair_pos (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) (W : Finset (Fin n))
    (C : Host n) (K l : ℕ) : 0 < atPair W C p a K l := by
  have := shapeMass_pos hn hp W C
  have := overlapCost_pos K l
  unfold atPair; positivity

theorem pair_upper (hp : 0 < p) (hp' : p ≤ 1) (hu : 1 ≤ ω)
    (hg : goodShape W C K ω p) (ho : o ∈ W) (hv : v ∈ W)
    (hl : (n:ℝ) ≤ (ω^8)^L) (hd : v ∉ reach C o (L+L))
    (ha : 0 < a) (r t : Fin n) (l : ℕ) :
    coin (pairs n) p (fun G => mark (atPair W C p a K l ≤
      amount (pushGraph C) (through W o v r t) G)) ≤ (1/a)^l := by
  have hn := Nat.zero_lt_of_lt o.isLt
  let R := through W o v r t
  let z := overlapCost K l * shapeMass W C p / (n:ℝ)^2
  have hz : 0 < z := div_pos (mul_pos (overlapCost_pos ..) (shapeMass_pos hn hp ..)) (by positivity)
  have hi := hg.2.2.1
  have hc := hg.2.2.2.1
  have he : R ⊆ places W o {r} univ := filter_subset ..
  have hf (f) (h : f ∈ R) : Set.InjOn f W := (mem_filter.mp (he h)).2.1
  have hy (f) (h : f ∈ R) : ({o,v} : Finset (Fin n)).image f ⊆ {r,t} := by
    have hr : f o = r := mem_singleton.mp (mem_filter.mp (he h)).2.2.1
    simp [hr,(mem_filter.mp h).2]
  have hw (f) (h : f ∈ R) :
      pushGraph C f ⊆ pairs n ∧ (pushGraph C f).card ≤ K :=
    ⟨push_simple (hf f h) hi hc,(push_card (hf f h) hi).le.trans hg.2.1⟩
  have hb (F : Host n) (hF : F.card ≤ l*K) : (∑ f ∈ R, p^(pushGraph C f \ F).card) ≤ z := by
    rw [le_div_iff₀' (by positivity : 0 < (n:ℝ)^2)]
    refine old_edge_sum hp o hg.1 hi hc hg.2.1 ((places_loc W o {r} univ).sub he) hf
      (insert_subset ho (singleton_subset_iff.mpr hv)) hy hF ?_ ?_
    · exact (card_insert_le ..).trans (by simp)
    intro f _
    exact far_mass hp hu hc hg.2.2.2.2 (filter_subset ..) hl hd
  have ht : z / (a*z) = 1/a := by field_simp
  rw [←ht]
  exact amount_high hp.le hp' hz.le (mul_pos ha hz) hw hb

end
end Flagship.Containers.Routing.Universality.Pivot
