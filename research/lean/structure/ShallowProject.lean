import ShallowRich

/-!
# Projecting local tests to the labels used by their points
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


def labels (f : Row B V) (S : Finset V) := univ.filter fun x => ¬ Disjoint S (f x)

def localFee (q : ℝ) (s : ℕ) (S : Finset V) := q^(max S.card s)

def charge (f : Row B V) (C : Graph V) (q : ℝ) (s : ℕ) :=
  ∑ S ∈ localTests f C, localFee q s S

omit [DecidableEq B] in
theorem contains (h : S ⊆ site f) : S ⊆ lift f (labels f S) := by
  intro v hv
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp (h hv)
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,
    not_disjoint_iff.mpr ⟨v,hv,hx⟩⟩,hx⟩

omit [DecidableEq B] in
theorem active (hs : S.Nonempty) (h : S ⊆ site f) : (labels f S).Nonempty := by
  obtain ⟨v,hv⟩ := hs
  obtain ⟨x,hx,_⟩ := mem_biUnion.mp (contains h hv)
  exact ⟨x,hx⟩

omit [DecidableEq B] in
theorem Width.exact (hf : Width f s) (h : S ⊆ lift f G) : labels f S ⊆ G := by
  intro x hx
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
  exact hf.label hv' (h hv)

omit [DecidableEq B] in
theorem Width.unit (hf : Width f s) (hs : S.Nonempty) (h : S ⊆ site f)
    (hq : 0 < q) (hu : q ≤ 1) :
    (q^s)^(labels f S).card ≤ localFee q s S := by
  have hc := card_le_card (contains h)
  rw [hf.size] at hc
  have hx := Nat.mul_le_mul_left s (card_pos.mpr (active hs h))
  rw [←pow_mul,localFee]
  exact pow_le_pow_of_le_one hq.le hu (max_le hc (by simpa using hx))

theorem Width.row_price (hf : Width f s) (hH : rich H k l univ)
    (hne : ∀ S ∈ C, S.Nonempty) (hc : ∀ G ∈ H, ∃ S ∈ C, S ⊆ lift f G)
    (hq : 0 < q) (hu : q ≤ 1) (hl : q^s ≤ l*(q^s)^k) :
    Fintype.card B*q^s ≤ 2*charge f C q s := by
  let L := (localTests f C).image (labels f)
  have hn (T) (ht : T ∈ L) : T.Nonempty := by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,h⟩ := mem_filter.mp hS
    exact active (hne _ hs) h
  have hh (G) (hg : G ∈ H) : ∃ T ∈ L, T ⊆ G := by
    obtain ⟨S,hs,h⟩ := hc _ hg
    have hm : S ∈ localTests f C := mem_filter.mpr ⟨hs,h.trans (lift_mono _ (subset_univ _))⟩
    exact ⟨_,mem_image_of_mem _ hm,hf.exact h⟩
  refine (linear_floor hH hn hh (by positivity) (pow_le_one₀ hq.le hu) hl).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [bill_sum]
  apply pay_by_decoding L (localTests f C) _ (localFee q s) (labels f)
    (fun _ _ => by unfold localFee; positivity)
  intro T ht
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
  obtain ⟨hs,h⟩ := mem_filter.mp hS
  exact ⟨S,hS,rfl,hf.unit (hne _ hs) h hq hu⟩

end
end Flagship.Containers.Routing.Traces.Rows
