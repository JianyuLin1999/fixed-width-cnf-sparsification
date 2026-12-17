import BuildScheduler

/-!
# Dispatching a suffix address and reading back the requested parity
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}
namespace Banks
variable [Fintype V] [Fintype X] [Fintype Z] [Fintype I] (Bnk : Banks X Z V)
variable {a : I → Ω → X} {z : I → Ω → Z}


def send (a : I → Ω → X) (z : I → Ω → Z) (b : I → Ω → Y)
    (d : Y) (v : V) (ω : Ω) : Y :=
  if h : ∃ i, Bnk.fires a z i v ω then b h.choose ω else d

def via (a : I → Ω → X) (z : I → Ω → Z) (x : V → Bit Ω) (i : I) : Bit Ω :=
  fun ω => parity (fun v => if Bnk.fires a z i v ω then x v ω else false)

omit [Fintype X] [Fintype Z] in
theorem send_exact (hz : Bnk.Clear a z univ) (b : I → Ω → Y) (d : Y)
    {i : I} {v : V} {ω : Ω} (h : Bnk.fires a z i v ω) :
    Bnk.send a z b d v ω = b i ω := by
  have he : ∃ j, Bnk.fires a z j v ω := ⟨i,h⟩
  unfold send
  rw [dif_pos he,hz he.choose (mem_univ _) i (mem_univ _) v ω he.choose_spec h]

def answers (a : I → Ω → X) (z : I → Ω → Z) (b : I → Ω → Y)
    (d : Y) (f : X → Y → Bool) (v : V) : Bit Ω :=
  fun ω => Bnk.write (fun x => f x (Bnk.send a z b d v ω)) v

omit [Fintype X] [Fintype Z] in
theorem decoded (hz : Bnk.Clear a z univ) (b : I → Ω → Y) (d : Y)
    (f : X → Y → Bool) (i : I) : Bnk.via a z (Bnk.answers a z b d f) i =
      fun ω => f (a i ω) (b i ω) := by
  funext ω
  change parity _ = _
  rw [← Bnk.recover (a i ω) (z i ω) (fun x => f x (b i ω))]
  congr 1
  funext v
  by_cases h : Bnk.fires a z i v ω
  · simp only [answers,Bnk.send_exact hz b d h,fires]
  simp [fires] at h
  simp [fires,h]

def testCost (rows dirs c : ℕ) := rows*dirs*(c+0+1+1)
def dispatchCost (inputs rows dirs c : ℕ) :=
  let t := testCost rows dirs c
  inputs*(t+c+2)+inputs*(t+1)+3
def viaCost (ports rows dirs c : ℕ) := ports*(testCost rows dirs c+0+1+1)

omit [Fintype I] in
theorem test_cost (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hz : ∀ i, Named S (z i) 0) (i : I) (v : V) :
    TestsIn S (Bnk.fires a z i v) (testCost (Fintype.card X) (Fintype.card Z) c) := by
  unfold testCost
  rw [←Fintype.card_prod]
  exact
    from_table hs ((ha i).product (hz i)) (fun p => Bnk.ask p.1 p.2 v)

theorem dispatch (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hz : ∀ i, Named S (z i) 0) (hl : Bnk.Clear a z univ)
    {b : I → Ω → Y} (d : Y) (v : V) {h : Y → W}
    (hb : ∀ i, Named S (fun ω => h (b i ω)) c) :
    Named S (fun ω => h (Bnk.send a z b d v ω))
      (dispatchCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) c) := by
  have ho := fun i => Bnk.test_cost hs ha hz i v
  intro x
  have hit := any_of hs (fun i => (ho i).conj (hb i x))
  have miss := (any_of hs ho).neg.conj (constant hs (h d = x))
  refine ((hit.disj miss).rel ?_).weaken (by unfold dispatchCost;dsimp;apply le_of_eq;ring)
  intro ω
  dsimp only
  constructor
  · rintro (⟨i,hi,hx⟩|⟨hn,hx⟩)
    · rw [Bnk.send_exact hl b d hi]
      exact hx
    simpa [send,hn] using hx
  intro hx
  by_cases h' : ∃ i, Bnk.fires a z i v ω
  · obtain ⟨i,hi⟩ := h'
    exact Or.inl ⟨i,hi,by rwa [Bnk.send_exact hl b d hi] at hx⟩
  exact Or.inr ⟨h',by simpa [send,h'] using hx⟩

omit [Fintype I] in
theorem via_cost (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hz : ∀ i, Named S (z i) 0) {u : V → Bit Ω} (hu : ∀ v, u v ∈ S)
    (i : I) :
    Made S (Bnk.via a z u i) (viaCost (Fintype.card V) (Fintype.card X)
      (Fintype.card Z) c) := by
  let b (v : V) : Bit Ω := fun ω => if Bnk.fires a z i v ω then u v ω else false
  have h (v : V) : Made S (b v) (testCost (Fintype.card X) (Fintype.card Z) c+0+1) := by
    have he : b v = truth (fun ω => Bnk.fires a z i v ω ∧ u v ω = true) := by
      apply iff_bit
      intro ω
      by_cases hv : Bnk.fires a z i v ω <;> simp [b,hv]
    rw [he]
    exact (Bnk.test_cost hs ha hz i v).conj (recorded (hu v))
  have he := make_parity hs univ (f:=b) (fun v _ => h v)
  rw [card_univ] at he
  exact he

end Banks

end
end Typical.Circuit
