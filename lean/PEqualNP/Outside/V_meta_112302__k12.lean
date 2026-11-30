import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Tree.Basic
import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_112302__k12_aux.Floor

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

end PEqualNP.Outside.V_meta_112302__k12_aux.Floor

namespace PEqualNP.Outside.V_meta_112302__k12_aux.Tree

def lookup {α : Type} (key : Nat) : BinaryTree (Nat × List α) → List α
  | .nil => []
  | .node (k,values) left right =>
    if key < k then lookup key left else if key = k then values else lookup key right

def checkRows {α : Type} (check : α → Bool) : BinaryTree (Nat × List α) → Bool
  | .nil => true
  | .node (_,values) left right => checkRows check left && values.all check && checkRows check right

theorem lookup_sound {α : Type} (check : α → Bool) (key : Nat)
    (tree : BinaryTree (Nat × List α)) (checked : checkRows check tree = true)
    (x : α) (mem : x ∈ lookup key tree) : check x = true := by
  induction tree with
  | nil => simp only [lookup, List.not_mem_nil] at mem
  | node entry left right ihl ihr =>
    rcases entry with ⟨k,values⟩
    have parts : (checkRows check left = true ∧ values.all check = true) ∧
        checkRows check right = true := by
      simpa only [checkRows, Bool.and_eq_true] using checked
    simp only [lookup] at mem
    split at mem
    · exact ihl parts.1.1 mem
    · split at mem
      · exact List.all_eq_true.mp parts.1.2 x mem
      · exact ihr parts.2 mem

theorem checkRows_node {α : Type} (check : α → Bool) (key : Nat) (values : List α)
    (left right : BinaryTree (Nat × List α))
    (hl : checkRows check left = true) (hv : values.all check = true)
    (hr : checkRows check right = true) :
    checkRows check (.node (key,values) left right) = true := by
  simp only [checkRows, Bool.and_eq_true]
  exact ⟨⟨hl,hv⟩,hr⟩

theorem check_layers {α : Type} (test : Nat → α → Bool) (top : Nat)
    (a b c d : BinaryTree (Nat × List α))
    (ha : checkRows (test 4) a = true) (hb : checkRows (test 5) b = true)
    (hc : checkRows (test 6) c = true) (hd : checkRows (test top) d = true) (k : Nat) :
    checkRows (test k) (if k=4 then a else if k=5 then b else if k=6 then c else if k=top then d else .nil) = true := by
  split_ifs with h4 h5 h6 ht
  · subst k; exact ha
  · subst k; exact hb
  · subst k; exact hc
  · subst k; exact hd
  · rfl

end PEqualNP.Outside.V_meta_112302__k12_aux.Tree

namespace PEqualNP.Outside.V_meta_112302__k12_aux.FSearch
open PEqualNP.Outside.V_meta_112302__k12_aux.Floor

def dispatchFresh (extra : Nat) (next : Nat → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w ∈ (a :: b :: r) then false else
      let v := sep w ||| base
      ((v == -1) && next extra (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
        ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

theorem dispatchFresh_complete {k extra : Nat} {a b z : W} {r kept : List W}
    (next : Nat → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hnew : z ∉ (a :: b :: r))
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatchFresh extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  dsimp only
  rw [if_neg hnew]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatchFresh extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatchFresh extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps g k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      have hnew : z ∉ (a :: b :: r) := by
        intro hz
        apply hout
        exact List.mem_toFinset.mpr (perm.mem_iff.mpr hz)
      apply dispatchFresh_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) hnew (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def fingerprint (ws : List W) : Fin 257 :=
  ⟨(ws.foldl (fun n w => n + w.toNat) 0) % 257, Nat.mod_lt _ (by decide)⟩

def key (k : Nat) (ws : List W) : Fin 257 :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then fingerprint ws else 0

def canonical (ws : List W) : List W :=
  List.insertionSort (fun a b => a.toNat ≤ b.toNat) ws

theorem canonical_perm (ws : List W) : (canonical ws).Perm ws :=
  List.perm_insertionSort _ ws

theorem canonical_set (ws : List W) : (canonical ws).toFinset=ws.toFinset := by
  ext x
  simpa only [List.mem_toFinset] using ((canonical_perm ws).mem_iff (a := x))

def normalized (k : Nat) (ws : List W) : List W :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then canonical ws else ws

theorem normalized_set (k : Nat) (ws : List W) : (normalized k ws).toFinset=ws.toFinset := by
  unfold normalized
  split
  · exact canonical_set ws
  · rfl

def raw (table : Nat → Fin 257 → List (List W)) : Nat → Nat → List W → Bool
  | 0, _, ws => ws == [goal] || ws == [~~~goal]
  | k+1, extra, ws => probe (fun e w =>
      if w.Nodup then
        let target := normalized k w
        if (table k (key k w)).any (fun v => v == target) then false else raw table k e w
      else false) extra ws

def run (table : Nat → Fin 257 → List (List W)) (k extra : Nat) (ws : List W) : Bool :=
  if ws.Nodup then
    let target := normalized k ws
    if (table k (key k ws)).any (fun v => v == target) then false else raw table k extra ws
  else false

def validNode (table : Nat → Fin 257 → List (List W)) (k : Nat) (ws : List W) : Bool :=
  decide ws.Nodup && decide (ws.length ≤ k+1) && (raw table k (k+1-ws.length) ws == false)

def Valid (table : Nat → Fin 257 → List (List W)) : Prop :=
  ∀ k b ws, ws ∈ table k b → validNode table k ws = true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem complete (table : Nat → Fin 257 → List (List W)) (valid : Valid table)
    {g : W} (hg : g = goal ∨ g = ~~~goal) (n : Nat) :
    ∀ (ws : List W) (extra : Nat), ws.Nodup → extra+ws.length=n+1 →
      live basicOps g n ws.toFinset → run table n extra ws = true := by
  induction n with
  | zero =>
    intro ws extra hn room h
    have rawYes (v : List W) (hv : v.Nodup) (he : live basicOps g 0 v.toFinset) :
        raw table 0 extra v = true := by
      rcases hg with rfl | rfl <;> simp [raw, hv, singleton_list hv he]
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid 0 _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized 0 ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g 0 v.toFinset := by rw [same]; exact h
      have yes := rawYes v val.1.1 liveV
      have yes' : raw table 0 (1-v.length) v = true := by
        simpa only [raw] using yes
      rw [val.2] at yes'
      contradiction
    · exact rawYes ws hn h
  | succ k ih =>
    intro ws extra hn room h
    have rawYes (v : List W) (e : Nat) (hv : v.Nodup) (hr : e+v.length=k+2)
        (he : live basicOps g (k+1) v.toFinset) : raw table (k+1) e v = true := by
      rw [raw]
      apply probe_complete hg v _ hv hr he
      intro w e hnd room h
      exact ih w e hnd room h
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid (k+1) _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized (k+1) ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g (k+1) v.toFinset := by rw [same]; exact h
      have yes := rawYes v (k+2-v.length) val.1.1 (by omega) liveV
      rw [val.2] at yes
      contradiction
    · exact rawYes ws extra hn room h

end PEqualNP.Outside.V_meta_112302__k12_aux.FSearch

namespace PEqualNP.Outside.V_meta_112302__k12_aux.FreeData
open PEqualNP.Outside.V_meta_112302__k12_aux.Floor
open PEqualNP.Outside.V_meta_112302__k12_aux.FSearch
open PEqualNP.Outside.V_meta_112302__k12_aux.Tree
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(BitVec.ofNat 256 (((17940659895948 * 18446744073709551616 + 14978818986927005942) * 18446744073709551616 + 2042682730252) * 18446744073709551616 + 4970584759679328438)),
(BitVec.ofNat 256 (((18446724045858456670 * 18446744073709551616 + 15833998899493103985) * 18446744073709551616 + 18446688977433251430) * 18446744073709551616 + 10609390123892498769)),
(BitVec.ofNat 256 (((11375887346378 * 18446744073709551616 + 13969984252798653810) * 18446744073709551616 + 15513549342859) * 18446744073709551616 + 416321297498329442)),
(BitVec.ofNat 256 (((14018694009331 * 18446744073709551616 + 432383827947991310) * 18446744073709551616 + 137304867056) * 18446744073709551616 + 1624128761630167046)),
(BitVec.ofNat 256 (((69222125047797 * 18446744073709551616 + 16151919844022514316) * 18446744073709551616 + 17454748929795) * 18446744073709551616 + 16226509112933441672)),
(BitVec.ofNat 256 (((18446729790071452684 * 18446744073709551616 + 4494835910220762755) * 18446744073709551616 + 52776558137344) * 18446744073709551616 + 576539917140659712))]

def a0 : W := 0
def b0 : W := (0x0000105122a8fe8c#64 ++ 0xcfdf7481e6a920f6#64 ++ 0x000001db9960e70c#64 ++ 0x44fb1080eea820b6#64: BitVec 256)
def c0 : W := (0xffffedc8e70cc45e#64 ++ 0xdbbdaa1b62366971#64 ++ 0xffffcde3e605ce66#64 ++ 0x933c201b52266151#64: BitVec 256)
def d0 : W := (0x00000a58a7b96aca#64 ++ 0xc1df5aa969dd5572#64 ++ 0x00000e1c0799088b#64 ++ 0x05c71203a9d15162#64: BitVec 256)
def e0 : W := (0x00000cbffb46d1f3#64 ++ 0x060022ccf776b10e#64 ++ 0x0000001ff80200f0#64 ++ 0x168a1080f2761006#64: BitVec 256)
def f0 : W := (0x00003ef5082c8ff5#64 ++ 0xe0272585878b728c#64 ++ 0x00000fe0001c0f03#64 ++ 0xe130241105096088#64: BitVec 256)
def g0 : W := (0xfffff30254d3340c#64 ++ 0x3e60dd721860ce83#64 ++ 0x0000300000001000#64 ++ 0x0800480000008e00#64: BitVec 256)
def h0 : W := (b0 &&& c0)
def i0 : W := (b0 ||| c0)
def j0 : W := (b0 &&& (~~~c0))
def k0 : W := (c0 &&& (~~~b0))
def l0 : W := (b0 &&& d0)
def m0 : W := (b0 ||| d0)
def n0 : W := (b0 &&& (~~~d0))
def o0 : W := (d0 &&& (~~~b0))
def p0 : W := (b0 &&& e0)
def q0 : W := (b0 ||| e0)
def r0 : W := (b0 &&& (~~~e0))
def s0 : W := (e0 &&& (~~~b0))
def t0 : W := (b0 &&& f0)
def u0 : W := (b0 ||| f0)
def v0 : W := (b0 &&& (~~~f0))
def w0 : W := (f0 &&& (~~~b0))
def x0 : W := (b0 &&& g0)
def y0 : W := (b0 ||| g0)
def z0 : W := (b0 &&& (~~~g0))
def a1 : W := (g0 &&& (~~~b0))
def b1 : W := (c0 &&& d0)
def c1 : W := (c0 ||| d0)
def d1 : W := (c0 &&& (~~~d0))
def e1 : W := (d0 &&& (~~~c0))
def f1 : W := (c0 &&& e0)
def g1 : W := (c0 ||| e0)
def h1 : W := (c0 &&& (~~~e0))
def i1 : W := (e0 &&& (~~~c0))
def j1 : W := (c0 &&& f0)
def k1 : W := (c0 ||| f0)
def l1 : W := (c0 &&& (~~~f0))
def m1 : W := (f0 &&& (~~~c0))
def n1 : W := (c0 &&& g0)
def o1 : W := (c0 ||| g0)
def p1 : W := (c0 &&& (~~~g0))
def q1 : W := (g0 &&& (~~~c0))
def r1 : W := (d0 &&& e0)
def s1 : W := (d0 ||| e0)
def t1 : W := (d0 &&& (~~~e0))
def u1 : W := (e0 &&& (~~~d0))
def v1 : W := (d0 &&& f0)
def w1 : W := (d0 ||| f0)
def x1 : W := (d0 &&& (~~~f0))
def y1 : W := (f0 &&& (~~~d0))
def z1 : W := (d0 &&& g0)
def a2 : W := (d0 ||| g0)
def b2 : W := (d0 &&& (~~~g0))
def c2 : W := (g0 &&& (~~~d0))
def d2 : W := (e0 &&& f0)
def e2 : W := (e0 ||| f0)
def f2 : W := (e0 &&& (~~~f0))
def g2 : W := (f0 &&& (~~~e0))
def h2 : W := (e0 &&& g0)
def i2 : W := (e0 ||| g0)
def j2 : W := (e0 &&& (~~~g0))
def k2 : W := (g0 &&& (~~~e0))
def l2 : W := (f0 &&& g0)
def m2 : W := (f0 ||| g0)
def n2 : W := (f0 &&& (~~~g0))
def o2 : W := (g0 &&& (~~~f0))
def p2 : W := (b0 &&& b1)
def q2 : W := (b0 ||| b1)
def r2 : W := (b0 &&& (~~~b1))
def s2 : W := (b1 &&& (~~~b0))
def t2 : W := (b0 &&& c1)
def u2 : W := (b0 ||| c1)
def v2 : W := (b0 &&& (~~~c1))
def w2 : W := (c1 &&& (~~~b0))
def x2 : W := (b0 &&& d1)
def y2 : W := (b0 ||| d1)
def z2 : W := (b0 &&& (~~~d1))
def a3 : W := (d1 &&& (~~~b0))
def b3 : W := (b0 &&& e1)
def c3 : W := (b0 ||| e1)
def d3 : W := (b0 &&& (~~~e1))
def e3 : W := (e1 &&& (~~~b0))
def f3 : W := (b0 &&& f1)
def g3 : W := (b0 ||| f1)
def h3 : W := (b0 &&& (~~~f1))
def i3 : W := (f1 &&& (~~~b0))
def j3 : W := (b0 &&& g1)
def k3 : W := (b0 ||| g1)
def l3 : W := (b0 &&& (~~~g1))
def m3 : W := (g1 &&& (~~~b0))
def n3 : W := (b0 &&& h1)
def o3 : W := (b0 ||| h1)
def p3 : W := (b0 &&& (~~~h1))
def q3 : W := (h1 &&& (~~~b0))
def r3 : W := (b0 &&& i1)
def s3 : W := (b0 ||| i1)
def t3 : W := (b0 &&& (~~~i1))
def u3 : W := (i1 &&& (~~~b0))
def v3 : W := (b0 &&& j1)
def w3 : W := (b0 ||| j1)
def x3 : W := (b0 &&& (~~~j1))
def y3 : W := (j1 &&& (~~~b0))
def z3 : W := (b0 &&& k1)
def a4 : W := (b0 ||| k1)
def b4 : W := (b0 &&& (~~~k1))
def c4 : W := (k1 &&& (~~~b0))
def d4 : W := (b0 &&& l1)
def e4 : W := (b0 ||| l1)
def f4 : W := (b0 &&& (~~~l1))
def g4 : W := (l1 &&& (~~~b0))
def h4 : W := (b0 &&& m1)
def i4 : W := (b0 ||| m1)
def j4 : W := (b0 &&& (~~~m1))
def k4 : W := (m1 &&& (~~~b0))
def l4 : W := (b0 &&& n1)
def m4 : W := (b0 ||| n1)
def n4 : W := (b0 &&& (~~~n1))
def o4 : W := (n1 &&& (~~~b0))
def p4 : W := (b0 &&& o1)
def q4 : W := (b0 ||| o1)
def r4 : W := (b0 &&& (~~~o1))
def s4 : W := (o1 &&& (~~~b0))
def t4 : W := (b0 &&& p1)
def u4 : W := (b0 ||| p1)
def v4 : W := (b0 &&& (~~~p1))
def w4 : W := (p1 &&& (~~~b0))
def x4 : W := (b0 &&& q1)
def y4 : W := (b0 ||| q1)
def z4 : W := (b0 &&& (~~~q1))
def a5 : W := (q1 &&& (~~~b0))
def b5 : W := (b0 &&& r1)
def c5 : W := (b0 ||| r1)
def d5 : W := (b0 &&& (~~~r1))
def e5 : W := (r1 &&& (~~~b0))
def f5 : W := (b0 &&& s1)
def g5 : W := (b0 ||| s1)
def h5 : W := (b0 &&& (~~~s1))
def i5 : W := (s1 &&& (~~~b0))
def j5 : W := (b0 &&& t1)
def k5 : W := (b0 ||| t1)
def l5 : W := (b0 &&& (~~~t1))
def m5 : W := (t1 &&& (~~~b0))
def n5 : W := (b0 &&& u1)
def o5 : W := (b0 ||| u1)
def p5 : W := (b0 &&& (~~~u1))
def q5 : W := (u1 &&& (~~~b0))
def r5 : W := (b0 &&& v1)
def s5 : W := (b0 ||| v1)
def t5 : W := (b0 &&& (~~~v1))
def u5 : W := (v1 &&& (~~~b0))
def v5 : W := (b0 &&& w1)
def w5 : W := (b0 ||| w1)
def x5 : W := (b0 &&& (~~~w1))
def y5 : W := (w1 &&& (~~~b0))
def z5 : W := (b0 &&& x1)
def a6 : W := (b0 ||| x1)
def b6 : W := (b0 &&& (~~~x1))
def c6 : W := (x1 &&& (~~~b0))
def d6 : W := (b0 &&& y1)
def e6 : W := (b0 ||| y1)
def f6 : W := (b0 &&& (~~~y1))
def g6 : W := (y1 &&& (~~~b0))
def h6 : W := (b0 &&& z1)
def i6 : W := (b0 ||| z1)
def j6 : W := (b0 &&& (~~~z1))
def k6 : W := (z1 &&& (~~~b0))
def l6 : W := (b0 &&& a2)
def m6 : W := (b0 ||| a2)
def n6 : W := (b0 &&& (~~~a2))
def o6 : W := (a2 &&& (~~~b0))
def p6 : W := (b0 &&& b2)
def q6 : W := (b0 ||| b2)
def r6 : W := (b0 &&& (~~~b2))
def s6 : W := (b2 &&& (~~~b0))
def t6 : W := (b0 &&& c2)
def u6 : W := (b0 ||| c2)
def v6 : W := (b0 &&& (~~~c2))
def w6 : W := (c2 &&& (~~~b0))
def x6 : W := (b0 &&& d2)
def y6 : W := (b0 ||| d2)
def z6 : W := (b0 &&& (~~~d2))
def a7 : W := (d2 &&& (~~~b0))
def b7 : W := (b0 &&& e2)
def c7 : W := (b0 ||| e2)
def d7 : W := (b0 &&& (~~~e2))
def e7 : W := (e2 &&& (~~~b0))
def f7 : W := (b0 &&& f2)
def g7 : W := (b0 ||| f2)
def h7 : W := (b0 &&& (~~~f2))
def i7 : W := (f2 &&& (~~~b0))
def j7 : W := (b0 &&& g2)
def k7 : W := (b0 ||| g2)
def l7 : W := (b0 &&& (~~~g2))
def m7 : W := (g2 &&& (~~~b0))
def n7 : W := (b0 &&& h2)
def o7 : W := (b0 ||| h2)
def p7 : W := (b0 &&& (~~~h2))
def q7 : W := (h2 &&& (~~~b0))
def r7 : W := (b0 &&& i2)
def s7 : W := (b0 ||| i2)
def t7 : W := (b0 &&& (~~~i2))
def u7 : W := (i2 &&& (~~~b0))
def v7 : W := (b0 &&& j2)
def w7 : W := (b0 ||| j2)
def x7 : W := (b0 &&& (~~~j2))
def y7 : W := (j2 &&& (~~~b0))
def z7 : W := (b0 &&& k2)
def a8 : W := (b0 ||| k2)
def b8 : W := (b0 &&& (~~~k2))
def c8 : W := (k2 &&& (~~~b0))
def d8 : W := (b0 &&& l2)
def e8 : W := (b0 ||| l2)
def f8 : W := (b0 &&& (~~~l2))
def g8 : W := (l2 &&& (~~~b0))
def h8 : W := (b0 &&& m2)
def i8 : W := (b0 ||| m2)
def j8 : W := (b0 &&& (~~~m2))
def k8 : W := (m2 &&& (~~~b0))
def l8 : W := (b0 &&& n2)
def m8 : W := (b0 ||| n2)
def n8 : W := (b0 &&& (~~~n2))
def o8 : W := (n2 &&& (~~~b0))
def p8 : W := (b0 &&& o2)
def q8 : W := (b0 ||| o2)
def r8 : W := (b0 &&& (~~~o2))
def s8 : W := (o2 &&& (~~~b0))
def t8 : W := (c0 ||| l0)
def u8 : W := (c0 &&& (~~~l0))
def v8 : W := (c0 &&& m0)
def w8 : W := (m0 &&& (~~~c0))
def x8 : W := (c0 ||| n0)
def y8 : W := (c0 &&& (~~~n0))
def z8 : W := (c0 ||| o0)
def a9 : W := (c0 &&& (~~~o0))
def b9 : W := (c0 ||| p0)
def c9 : W := (c0 &&& (~~~p0))
def d9 : W := (c0 &&& q0)
def e9 : W := (q0 &&& (~~~c0))
def f9 : W := (c0 ||| r0)
def g9 : W := (c0 &&& (~~~r0))
def h9 : W := (c0 ||| s0)
def i9 : W := (c0 &&& (~~~s0))
def j9 : W := (c0 ||| t0)
def k9 : W := (c0 &&& (~~~t0))
def l9 : W := (c0 &&& u0)
def m9 : W := (u0 &&& (~~~c0))
def n9 : W := (c0 ||| v0)
def o9 : W := (c0 &&& (~~~v0))
def p9 : W := (c0 ||| w0)
def q9 : W := (c0 &&& (~~~w0))
def r9 : W := (c0 ||| x0)
def s9 : W := (c0 &&& (~~~x0))
def t9 : W := (c0 &&& y0)
def u9 : W := (y0 &&& (~~~c0))
def v9 : W := (c0 ||| z0)
def w9 : W := (c0 &&& (~~~z0))
def x9 : W := (c0 ||| a1)
def y9 : W := (c0 &&& (~~~a1))
def z9 : W := (c0 &&& r1)
def a10 : W := (c0 ||| r1)
def b10 : W := (c0 &&& (~~~r1))
def c10 : W := (r1 &&& (~~~c0))
def d10 : W := (c0 &&& s1)
def e10 : W := (c0 ||| s1)
def f10 : W := (c0 &&& (~~~s1))
def g10 : W := (s1 &&& (~~~c0))
def h10 : W := (c0 &&& t1)
def i10 : W := (c0 ||| t1)
def j10 : W := (c0 &&& (~~~t1))
def k10 : W := (t1 &&& (~~~c0))
def l10 : W := (c0 &&& u1)
def m10 : W := (c0 ||| u1)
def n10 : W := (c0 &&& (~~~u1))
def o10 : W := (u1 &&& (~~~c0))
def p10 : W := (c0 &&& v1)
def q10 : W := (c0 ||| v1)
def r10 : W := (c0 &&& (~~~v1))
def s10 : W := (v1 &&& (~~~c0))
def t10 : W := (c0 &&& w1)
def u10 : W := (c0 ||| w1)
def v10 : W := (c0 &&& (~~~w1))
def w10 : W := (w1 &&& (~~~c0))
def x10 : W := (c0 &&& x1)
def y10 : W := (c0 ||| x1)
def z10 : W := (c0 &&& (~~~x1))
def a11 : W := (x1 &&& (~~~c0))
def b11 : W := (c0 &&& y1)
def c11 : W := (c0 ||| y1)
def d11 : W := (c0 &&& (~~~y1))
def e11 : W := (y1 &&& (~~~c0))
def f11 : W := (c0 &&& z1)
def g11 : W := (c0 ||| z1)
def h11 : W := (c0 &&& (~~~z1))
def i11 : W := (z1 &&& (~~~c0))
def j11 : W := (c0 &&& a2)
def k11 : W := (c0 ||| a2)
def l11 : W := (c0 &&& (~~~a2))
def m11 : W := (a2 &&& (~~~c0))
def n11 : W := (c0 &&& b2)
def o11 : W := (c0 ||| b2)
def p11 : W := (c0 &&& (~~~b2))
def q11 : W := (b2 &&& (~~~c0))
def r11 : W := (c0 &&& c2)
def s11 : W := (c0 ||| c2)
def t11 : W := (c0 &&& (~~~c2))
def u11 : W := (c2 &&& (~~~c0))
def v11 : W := (c0 &&& d2)
def w11 : W := (c0 ||| d2)
def x11 : W := (c0 &&& (~~~d2))
def y11 : W := (d2 &&& (~~~c0))
def z11 : W := (c0 &&& e2)
def a12 : W := (c0 ||| e2)
def b12 : W := (c0 &&& (~~~e2))
def c12 : W := (e2 &&& (~~~c0))
def d12 : W := (c0 &&& f2)
def e12 : W := (c0 ||| f2)
def f12 : W := (c0 &&& (~~~f2))
def g12 : W := (f2 &&& (~~~c0))
def h12 : W := (c0 &&& g2)
def i12 : W := (c0 ||| g2)
def j12 : W := (c0 &&& (~~~g2))
def k12 : W := (g2 &&& (~~~c0))
def l12 : W := (c0 &&& h2)
def m12 : W := (c0 ||| h2)
def n12 : W := (c0 &&& (~~~h2))
def o12 : W := (h2 &&& (~~~c0))
def p12 : W := (c0 &&& i2)
def q12 : W := (c0 ||| i2)
def r12 : W := (c0 &&& (~~~i2))
def s12 : W := (i2 &&& (~~~c0))
def t12 : W := (c0 &&& j2)
def u12 : W := (c0 ||| j2)
def v12 : W := (c0 &&& (~~~j2))
def w12 : W := (j2 &&& (~~~c0))
def x12 : W := (c0 &&& k2)
def y12 : W := (c0 ||| k2)
def z12 : W := (c0 &&& (~~~k2))
def a13 : W := (k2 &&& (~~~c0))
def b13 : W := (c0 &&& l2)
def c13 : W := (c0 ||| l2)
def d13 : W := (c0 &&& (~~~l2))
def e13 : W := (l2 &&& (~~~c0))
def f13 : W := (c0 &&& m2)
def g13 : W := (c0 ||| m2)
def h13 : W := (c0 &&& (~~~m2))
def i13 : W := (m2 &&& (~~~c0))
def j13 : W := (c0 &&& n2)
def k13 : W := (c0 ||| n2)
def l13 : W := (c0 &&& (~~~n2))
def m13 : W := (n2 &&& (~~~c0))
def n13 : W := (c0 &&& o2)
def o13 : W := (c0 ||| o2)
def p13 : W := (c0 &&& (~~~o2))
def q13 : W := (o2 &&& (~~~c0))
def r13 : W := (d0 ||| h0)
def s13 : W := (d0 &&& (~~~h0))
def t13 : W := (d0 &&& i0)
def u13 : W := (i0 &&& (~~~d0))
def v13 : W := (d0 ||| j0)
def w13 : W := (d0 &&& (~~~j0))
def x13 : W := (d0 ||| k0)
def y13 : W := (d0 &&& (~~~k0))
def z13 : W := (d0 ||| p0)
def a14 : W := (d0 &&& (~~~p0))
def b14 : W := (d0 &&& q0)
def c14 : W := (q0 &&& (~~~d0))
def d14 : W := (d0 ||| r0)
def e14 : W := (d0 &&& (~~~r0))
def f14 : W := (d0 ||| s0)
def g14 : W := (d0 &&& (~~~s0))
def h14 : W := (d0 ||| t0)
def i14 : W := (d0 &&& (~~~t0))
def j14 : W := (d0 &&& u0)
def k14 : W := (u0 &&& (~~~d0))
def l14 : W := (d0 ||| v0)
def m14 : W := (d0 &&& (~~~v0))
def n14 : W := (d0 ||| w0)
def o14 : W := (d0 &&& (~~~w0))
def p14 : W := (d0 ||| x0)
def q14 : W := (d0 &&& (~~~x0))
def r14 : W := (d0 &&& y0)
def s14 : W := (y0 &&& (~~~d0))
def t14 : W := (d0 ||| z0)
def u14 : W := (d0 &&& (~~~z0))
def v14 : W := (d0 ||| a1)
def w14 : W := (d0 &&& (~~~a1))
def x14 : W := (d0 ||| f1)
def y14 : W := (d0 &&& (~~~f1))
def z14 : W := (d0 &&& g1)
def a15 : W := (g1 &&& (~~~d0))
def b15 : W := (d0 ||| h1)
def c15 : W := (d0 &&& (~~~h1))
def d15 : W := (d0 ||| i1)
def e15 : W := (d0 &&& (~~~i1))
def f15 : W := (d0 ||| j1)
def g15 : W := (d0 &&& (~~~j1))
def h15 : W := (d0 &&& k1)
def i15 : W := (k1 &&& (~~~d0))
def j15 : W := (d0 ||| l1)
def k15 : W := (d0 &&& (~~~l1))
def l15 : W := (d0 ||| m1)
def m15 : W := (d0 &&& (~~~m1))
def n15 : W := (d0 ||| n1)
def o15 : W := (d0 &&& (~~~n1))
def p15 : W := (d0 &&& o1)
def q15 : W := (o1 &&& (~~~d0))
def r15 : W := (d0 ||| p1)
def s15 : W := (d0 &&& (~~~p1))
def t15 : W := (d0 ||| q1)
def u15 : W := (d0 &&& (~~~q1))
def v15 : W := (d0 &&& d2)
def w15 : W := (d0 ||| d2)
def x15 : W := (d0 &&& (~~~d2))
def y15 : W := (d2 &&& (~~~d0))
def z15 : W := (d0 &&& e2)
def a16 : W := (d0 ||| e2)
def b16 : W := (d0 &&& (~~~e2))
def c16 : W := (e2 &&& (~~~d0))
def d16 : W := (d0 &&& f2)
def e16 : W := (d0 ||| f2)
def f16 : W := (d0 &&& (~~~f2))
def g16 : W := (f2 &&& (~~~d0))
def h16 : W := (d0 &&& g2)
def i16 : W := (d0 ||| g2)
def j16 : W := (d0 &&& (~~~g2))
def k16 : W := (g2 &&& (~~~d0))
def l16 : W := (d0 &&& h2)
def m16 : W := (d0 ||| h2)
def n16 : W := (d0 &&& (~~~h2))
def o16 : W := (h2 &&& (~~~d0))
def p16 : W := (d0 &&& i2)
def q16 : W := (d0 ||| i2)
def r16 : W := (d0 &&& (~~~i2))
def s16 : W := (i2 &&& (~~~d0))
def t16 : W := (d0 &&& j2)
def u16 : W := (d0 ||| j2)
def v16 : W := (d0 &&& (~~~j2))
def w16 : W := (j2 &&& (~~~d0))
def x16 : W := (d0 &&& k2)
def y16 : W := (d0 ||| k2)
def z16 : W := (d0 &&& (~~~k2))
def a17 : W := (k2 &&& (~~~d0))
def b17 : W := (d0 &&& l2)
def c17 : W := (d0 ||| l2)
def d17 : W := (d0 &&& (~~~l2))
def e17 : W := (l2 &&& (~~~d0))
def f17 : W := (d0 &&& m2)
def g17 : W := (d0 ||| m2)
def h17 : W := (d0 &&& (~~~m2))
def i17 : W := (m2 &&& (~~~d0))
def j17 : W := (d0 &&& n2)
def k17 : W := (d0 ||| n2)
def l17 : W := (d0 &&& (~~~n2))
def m17 : W := (n2 &&& (~~~d0))
def n17 : W := (d0 &&& o2)
def o17 : W := (d0 ||| o2)
def p17 : W := (d0 &&& (~~~o2))
def q17 : W := (o2 &&& (~~~d0))
def r17 : W := (e0 ||| h0)
def s17 : W := (e0 &&& (~~~h0))
def t17 : W := (e0 &&& i0)
def u17 : W := (i0 &&& (~~~e0))
def v17 : W := (e0 ||| j0)
def w17 : W := (e0 &&& (~~~j0))
def x17 : W := (e0 ||| k0)
def y17 : W := (e0 &&& (~~~k0))
def z17 : W := (e0 ||| l0)
def a18 : W := (e0 &&& (~~~l0))
def b18 : W := (e0 &&& m0)
def c18 : W := (m0 &&& (~~~e0))
def d18 : W := (e0 ||| n0)
def e18 : W := (e0 &&& (~~~n0))
def f18 : W := (e0 ||| o0)
def g18 : W := (e0 &&& (~~~o0))
def h18 : W := (e0 ||| t0)
def i18 : W := (e0 &&& (~~~t0))
def j18 : W := (e0 &&& u0)
def k18 : W := (u0 &&& (~~~e0))
def l18 : W := (e0 ||| v0)
def m18 : W := (e0 &&& (~~~v0))
def n18 : W := (e0 ||| w0)
def o18 : W := (e0 &&& (~~~w0))
def p18 : W := (e0 ||| x0)
def q18 : W := (e0 &&& (~~~x0))
def r18 : W := (e0 &&& y0)
def s18 : W := (y0 &&& (~~~e0))
def t18 : W := (e0 ||| z0)
def u18 : W := (e0 &&& (~~~z0))
def v18 : W := (e0 ||| a1)
def w18 : W := (e0 &&& (~~~a1))
def x18 : W := (e0 ||| b1)
def y18 : W := (e0 &&& (~~~b1))
def z18 : W := (e0 &&& c1)
def a19 : W := (c1 &&& (~~~e0))
def b19 : W := (e0 ||| d1)
def c19 : W := (e0 &&& (~~~d1))
def d19 : W := (e0 ||| e1)
def e19 : W := (e0 &&& (~~~e1))
def f19 : W := (e0 ||| j1)
def g19 : W := (e0 &&& (~~~j1))
def h19 : W := (e0 &&& k1)
def i19 : W := (k1 &&& (~~~e0))
def j19 : W := (e0 ||| l1)
def k19 : W := (e0 &&& (~~~l1))
def l19 : W := (e0 ||| m1)
def m19 : W := (e0 &&& (~~~m1))
def n19 : W := (e0 ||| n1)
def o19 : W := (e0 &&& (~~~n1))
def p19 : W := (e0 &&& o1)
def q19 : W := (o1 &&& (~~~e0))
def r19 : W := (e0 ||| p1)
def s19 : W := (e0 &&& (~~~p1))
def t19 : W := (e0 ||| q1)
def u19 : W := (e0 &&& (~~~q1))
def v19 : W := (e0 ||| v1)
def w19 : W := (e0 &&& (~~~v1))
def x19 : W := (e0 &&& w1)
def y19 : W := (w1 &&& (~~~e0))
def z19 : W := (e0 ||| x1)
def a20 : W := (e0 &&& (~~~x1))
def b20 : W := (e0 ||| y1)
def c20 : W := (e0 &&& (~~~y1))
def d20 : W := (e0 ||| z1)
def e20 : W := (e0 &&& (~~~z1))
def f20 : W := (e0 &&& a2)
def g20 : W := (a2 &&& (~~~e0))
def h20 : W := (e0 ||| b2)
def i20 : W := (e0 &&& (~~~b2))
def j20 : W := (e0 ||| c2)
def k20 : W := (e0 &&& (~~~c2))
def l20 : W := (e0 ||| l2)
def m20 : W := (e0 &&& m2)
def n20 : W := (e0 ||| m2)
def o20 : W := (e0 &&& (~~~m2))
def p20 : W := (m2 &&& (~~~e0))
def q20 : W := (e0 ||| n2)
def r20 : W := (n2 &&& (~~~e0))
def s20 : W := (e0 ||| o2)
def t20 : W := (o2 &&& (~~~e0))
def u20 : W := (f0 ||| h0)
def v20 : W := (f0 &&& (~~~h0))
def w20 : W := (f0 &&& i0)
def x20 : W := (i0 &&& (~~~f0))
def y20 : W := (f0 ||| j0)
def z20 : W := (f0 &&& (~~~j0))
def a21 : W := (f0 ||| k0)
def b21 : W := (f0 &&& (~~~k0))
def c21 : W := (f0 ||| l0)
def d21 : W := (f0 &&& (~~~l0))
def e21 : W := (f0 &&& m0)
def f21 : W := (m0 &&& (~~~f0))
def g21 : W := (f0 ||| n0)
def h21 : W := (f0 &&& (~~~n0))
def i21 : W := (f0 ||| o0)
def j21 : W := (f0 &&& (~~~o0))
def k21 : W := (f0 ||| p0)
def l21 : W := (f0 &&& (~~~p0))
def m21 : W := (f0 &&& q0)
def n21 : W := (q0 &&& (~~~f0))
def o21 : W := (f0 ||| r0)
def p21 : W := (f0 &&& (~~~r0))
def q21 : W := (f0 ||| s0)
def r21 : W := (f0 &&& (~~~s0))
def s21 : W := (f0 ||| x0)
def t21 : W := (f0 &&& (~~~x0))
def u21 : W := (f0 &&& y0)
def v21 : W := (y0 &&& (~~~f0))
def w21 : W := (f0 ||| z0)
def x21 : W := (f0 &&& (~~~z0))
def y21 : W := (f0 ||| a1)
def z21 : W := (f0 &&& (~~~a1))
def a22 : W := (f0 ||| b1)
def b22 : W := (f0 &&& (~~~b1))
def c22 : W := (f0 &&& c1)
def d22 : W := (c1 &&& (~~~f0))
def e22 : W := (f0 ||| d1)
def f22 : W := (f0 &&& (~~~d1))
def g22 : W := (f0 ||| e1)
def h22 : W := (f0 &&& (~~~e1))
def i22 : W := (f0 ||| f1)
def j22 : W := (f0 &&& (~~~f1))
def k22 : W := (f0 &&& g1)
def l22 : W := (g1 &&& (~~~f0))
def m22 : W := (f0 ||| h1)
def n22 : W := (f0 &&& (~~~h1))
def o22 : W := (f0 ||| i1)
def p22 : W := (f0 &&& (~~~i1))
def q22 : W := (f0 ||| n1)
def r22 : W := (f0 &&& (~~~n1))
def s22 : W := (f0 &&& o1)
def t22 : W := (o1 &&& (~~~f0))
def u22 : W := (f0 ||| p1)
def v22 : W := (f0 &&& (~~~p1))
def w22 : W := (f0 ||| q1)
def x22 : W := (f0 &&& (~~~q1))
def y22 : W := (f0 ||| r1)
def z22 : W := (f0 &&& (~~~r1))
def a23 : W := (f0 &&& s1)
def b23 : W := (s1 &&& (~~~f0))
def c23 : W := (f0 ||| t1)
def d23 : W := (f0 &&& (~~~t1))
def e23 : W := (f0 ||| u1)
def f23 : W := (f0 &&& (~~~u1))
def g23 : W := (f0 ||| z1)
def h23 : W := (f0 &&& (~~~z1))
def i23 : W := (f0 &&& a2)
def j23 : W := (a2 &&& (~~~f0))
def k23 : W := (f0 ||| b2)
def l23 : W := (f0 &&& (~~~b2))
def m23 : W := (f0 ||| c2)
def n23 : W := (f0 &&& (~~~c2))
def o23 : W := (f0 ||| h2)
def p23 : W := (f0 &&& i2)
def q23 : W := (i2 &&& (~~~f0))
def r23 : W := (f0 ||| j2)
def s23 : W := (f0 ||| k2)
def t23 : W := (g0 ||| h0)
def u23 : W := (g0 &&& (~~~h0))
def v23 : W := (g0 &&& i0)
def w23 : W := (i0 &&& (~~~g0))
def x23 : W := (g0 ||| j0)
def y23 : W := (g0 &&& (~~~j0))
def z23 : W := (g0 ||| k0)
def a24 : W := (g0 &&& (~~~k0))
def b24 : W := (g0 ||| l0)
def c24 : W := (g0 &&& (~~~l0))
def d24 : W := (g0 &&& m0)
def e24 : W := (m0 &&& (~~~g0))
def f24 : W := (g0 ||| n0)
def g24 : W := (g0 &&& (~~~n0))
def h24 : W := (g0 ||| o0)
def i24 : W := (g0 &&& (~~~o0))
def j24 : W := (g0 ||| p0)
def k24 : W := (g0 &&& (~~~p0))
def l24 : W := (g0 &&& q0)
def m24 : W := (q0 &&& (~~~g0))
def n24 : W := (g0 ||| r0)
def o24 : W := (g0 &&& (~~~r0))
def p24 : W := (g0 ||| s0)
def q24 : W := (g0 &&& (~~~s0))
def r24 : W := (g0 ||| t0)
def s24 : W := (g0 &&& (~~~t0))
def t24 : W := (g0 &&& u0)
def u24 : W := (u0 &&& (~~~g0))
def v24 : W := (g0 ||| v0)
def w24 : W := (g0 &&& (~~~v0))
def x24 : W := (g0 ||| w0)
def y24 : W := (g0 &&& (~~~w0))
def z24 : W := (g0 ||| b1)
def a25 : W := (g0 &&& (~~~b1))
def b25 : W := (g0 &&& c1)
def c25 : W := (c1 &&& (~~~g0))
def d25 : W := (g0 ||| d1)
def e25 : W := (g0 &&& (~~~d1))
def f25 : W := (g0 ||| e1)
def g25 : W := (g0 &&& (~~~e1))
def h25 : W := (g0 ||| f1)
def i25 : W := (g0 &&& (~~~f1))
def j25 : W := (g0 &&& g1)
def k25 : W := (g1 &&& (~~~g0))
def l25 : W := (g0 ||| h1)
def m25 : W := (g0 &&& (~~~h1))
def n25 : W := (g0 ||| i1)
def o25 : W := (g0 &&& (~~~i1))
def p25 : W := (g0 ||| j1)
def q25 : W := (g0 &&& (~~~j1))
def r25 : W := (g0 &&& k1)
def s25 : W := (k1 &&& (~~~g0))
def t25 : W := (g0 ||| l1)
def u25 : W := (g0 &&& (~~~l1))
def v25 : W := (g0 ||| m1)
def w25 : W := (g0 &&& (~~~m1))
def x25 : W := (g0 ||| r1)
def y25 : W := (g0 &&& (~~~r1))
def z25 : W := (g0 &&& s1)
def a26 : W := (s1 &&& (~~~g0))
def b26 : W := (g0 ||| t1)
def c26 : W := (g0 &&& (~~~t1))
def d26 : W := (g0 ||| u1)
def e26 : W := (g0 &&& (~~~u1))
def f26 : W := (g0 ||| v1)
def g26 : W := (g0 &&& (~~~v1))
def h26 : W := (g0 &&& w1)
def i26 : W := (w1 &&& (~~~g0))
def j26 : W := (g0 ||| x1)
def k26 : W := (g0 &&& (~~~x1))
def l26 : W := (g0 ||| y1)
def m26 : W := (g0 &&& (~~~y1))
def n26 : W := (g0 ||| d2)
def o26 : W := (g0 &&& e2)
def p26 : W := (e2 &&& (~~~g0))
def q26 : W := (g0 ||| f2)
def r26 : W := (g0 ||| g2)
def s26 : W := (l0 ||| g1)
def t26 : W := (h1 &&& (~~~l0))
def u26 : W := (l0 &&& k1)
def v26 : W := (k1 &&& (~~~l0))
def w26 : W := (l0 ||| n1)
def x26 : W := (l0 &&& (~~~n1))
def y26 : W := (l0 &&& (~~~q1))
def z26 : W := (w1 &&& (~~~l0))
def a27 : W := (l0 ||| y1)
def b27 : W := (l0 ||| d2)
def c27 : W := (l0 ||| e2)
def d27 : W := (l0 ||| f2)
def e27 : W := (g2 &&& (~~~l0))
def f27 : W := (l0 ||| i2)
def g27 : W := (l0 &&& (~~~i2))
def h27 : W := (l0 ||| l2)
def i27 : W := (o0 ||| d2)
def j27 : W := (o0 ||| f2)
def k27 : W := (o0 &&& (~~~i2))
def l27 : W := (k1 &&& (~~~q0))
def m27 : W := (q0 ||| n1)
def n27 : W := (q0 ||| q1)
def o27 : W := (q0 &&& w1)
def p27 : W := (q0 &&& (~~~y1))
def q27 : W := (q0 &&& (~~~z1))
def r27 : W := (q0 &&& (~~~d2))
def s27 : W := (q0 &&& (~~~f2))
def t27 : W := (q0 ||| l2)
def u27 : W := (q0 ||| o2)
def v27 : W := (w1 &&& (~~~r0))
def w27 : W := (r0 ||| y1)
def x27 : W := (y0 ||| f1)
def y27 : W := (y0 ||| d2)
def z27 : W := (y0 ||| f2)
def a28 : W := (z0 &&& (~~~y1))
def b28 : W := (z0 &&& (~~~d2))
def c28 : W := (k1 &&& (~~~u1))
def d28 : W := (k1 &&& (~~~d2))
def e28 : W := (k1 &&& (~~~g2))
def f28 : W := (l1 ||| u1)
def g28 : W := (s1 &&& (~~~r1))
def h28 : W := (b0 ||| v10)
def i28 : W := (b0 &&& (~~~i15))
def j28 : W := (b0 &&& w15)
def k28 : W := (w15 &&& (~~~b0))
def l28 : W := (c0 ||| h5)
def m28 : W := (c0 ||| m5)
def n28 : W := (c0 &&& (~~~m5))
def o28 : W := (c0 ||| r5)
def p28 : W := (c0 &&& (~~~r5))
def q28 : W := (c0 ||| h6)
def r28 : W := (c0 &&& (~~~h6))
def s28 : W := (c0 &&& s7)
def t28 : W := (s7 &&& (~~~c0))
def u28 : W := (c0 &&& (~~~c14))
def v28 : W := (c0 ||| d21)
def w28 : W := (c0 &&& (~~~d21))
def x28 : W := (c0 ||| e27)
def y28 : W := (c0 &&& (~~~e27))
def z28 : W := (c0 &&& f27)
def a29 : W := (f27 &&& (~~~c0))
def b29 : W := (d0 &&& (~~~q3))
def c29 : W := (d0 &&& (~~~c4))
def d29 : W := (d0 &&& (~~~m7))
def e29 : W := (d0 &&& s7)
def f29 : W := (d0 &&& (~~~e9))
def g29 : W := (d0 ||| k19)
def h29 : W := (d0 ||| m20)
def i29 : W := (d0 &&& (~~~m21))
def j29 : W := (d0 ||| p21)
def k29 : W := (d0 ||| p23)
def l29 : W := (d0 &&& (~~~l24))
def m29 : W := (d0 &&& (~~~l27))
def n29 : W := (d0 &&& n27)
def o29 : W := (d0 &&& u27)
def p29 : W := (d0 &&& x27)
def q29 : W := (d0 &&& z27)
def r29 : W := (e0 ||| z3)
def s29 : W := (e0 ||| f6)
def t29 : W := (e0 ||| l6)
def u29 : W := (e0 ||| p6)
def v29 : W := (e0 ||| v10)
def w29 : W := (e0 &&& (~~~v10))
def x29 : W := (e0 ||| r14)
def y29 : W := (e0 &&& g17)
def z29 : W := (e0 ||| r25)
def a30 : W := (e0 ||| u26)
def b30 : W := (e0 ||| w26)
def c30 : W := (e0 ||| x26)
def d30 : W := (e0 ||| y26)
def e30 : W := (e0 ||| h27)
def f30 : W := (e0 ||| a28)
def g30 : W := (f0 ||| p2)
def h30 : W := (f0 &&& (~~~p2))
def i30 : W := (f0 ||| h5)
def j30 : W := (f0 &&& (~~~h5))
def k30 : W := (f0 ||| m5)
def l30 : W := (f0 &&& (~~~m5))
def m30 : W := (f0 ||| h6)
def n30 : W := (f0 &&& s7)
def o30 : W := (s7 &&& (~~~f0))
def p30 : W := (f0 ||| n10)
def q30 : W := (f0 ||| j11)
def r30 : W := (f0 ||| p15)
def s30 : W := (f0 &&& q16)
def t30 : W := (f0 &&& z17)
def u30 : W := (z17 &&& (~~~f0))
def v30 : W := (f0 ||| l24)
def w30 : W := (f0 ||| t26)
def x30 : W := (f0 &&& (~~~t26))
def y30 : W := (f0 &&& f27)
def z30 : W := (f27 &&& (~~~f0))
def a31 : W := (g0 ||| p2)
def b31 : W := (g0 &&& (~~~p2))
def c31 : W := (g0 ||| r5)
def d31 : W := (g0 ||| y15)
def e31 : W := (g0 ||| u26)
def f31 : W := (l0 ||| o19)
def g31 : W := (l0 ||| e20)
def h31 : W := (g28 &&& (~~~l0))
def i31 : W := (k1 &&& (~~~m5))
def j31 : W := (k1 &&& s7)
def k31 : W := (k1 &&& s26)
def l31 : W := (l1 ||| t26)
def m31 : W := (z17 &&& (~~~n1))
def n31 : W := (o1 &&& s26)
def o31 : W := (p1 ||| t26)
def p31 : W := (s1 &&& (~~~l27))
def q31 : W := (s1 &&& m27)
def r31 : W := (s1 &&& n27)
def s31 : W := (s1 &&& q27)
def t31 : W := (s1 &&& t27)
def u31 : W := (s1 &&& u27)
def v31 : W := (m2 &&& c27)
def w31 : W := (m2 &&& f27)
def x31 : W := (o14 &&& (~~~q3))
def y31 : W := (q3 ||| a22)
def z31 : W := (z3 &&& (~~~g16))
def a32 : W := (z3 &&& g17)
def b32 : W := (b4 ||| z17)
def c32 : W := (c4 &&& (~~~g16))
def d32 : W := (c4 &&& g17)
def e32 : W := (d4 ||| z17)
def f32 : W := (l4 ||| z17)
def g32 : W := (o4 ||| a22)
def h32 : W := (x4 ||| z17)
def i32 : W := (f6 ||| p18)
def j32 : W := (z17 &&& (~~~h6))
def k32 : W := (s7 &&& o14)
def l32 : W := (d8 ||| z17)
def m32 : W := (j8 ||| z17)
def n32 : W := (p8 ||| z17)
def o32 : W := (n10 ||| q22)
def p32 : W := (x12 ||| a22)
def T0 : List W := [f0,g0]
def T1 : List W := [l1,g0]
def T2 : List W := [n10,g0]
def T3 : List W := [c0,g0]
def T4 : List W := [c0,n26]
def T5 : List W := [w11,g0]
def T6 : List W := [g1,g0]
def T7 : List W := [c1,g0]
def T8 : List W := [c2,g0]
def T9 : List W := [k2,g0]
def T10 : List W := [g0,y0]
def T11 : List W := [g0,a2]
def T12 : List W := [g0,i0]
def T13 : List W := [g0,i2]
def T14 : List W := [g0,o1]
def T15 : List W := [g0,m2]
def T16 : List W := [g0,p30]
def T17 : List W := [g0,q30]
def T18 : List W := [g0,k1]
def T19 : List W := [n26,k1]
def T20 : List W := [m2,k1]
def T21 : List W := e0::T18
def T22 : List W := b0::T18
def T23 : List W := b0::T19
def T24 : List W := q0::T18
def T25 : List W := f0::T1
def T26 : List W := [f0,x11,g0]
def T27 : List W := f0::T2
def T28 : List W := [f0,j11,g0]
def T29 : List W := f0::T3
def T30 : List W := f0::T4
def T31 : List W := f0::T5
def T32 : List W := f0::T18
def T33 : List W := g23::T3
def T34 : List W := u0::T3
def T35 : List W := a22::T3
def T36 : List W := w1::T3
def T37 : List W := w1::T18
def T38 : List W := e2::T3
def T39 : List W := o2::T3
def T40 : List W := l1::T3
def T41 : List W := l1::T18
def T42 : List W := n1::T3
def T43 : List W := h1::T3
def T44 : List W := a1::T3
def T45 : List W := d1::T3
def T46 : List W := k0::T3
def T47 : List W := c0::T6
def T48 : List W := c0::T7
def T49 : List W := c0::T8
def T50 : List W := c0::T9
def T51 : List W := c0::T10
def T52 : List W := c0::T11
def T53 : List W := c0::T12
def T54 : List W := c0::T13
def T55 : List W := c0::T14
def T56 : List W := c0::T15
def T57 : List W := c0::T18
def T58 : List W := g0::T20
def T59 : List W := e0::T22
def T60 : List W := e0::T25
def T61 : List W := e0::T29
def T62 : List W := e0::T32
def T63 : List W := e0::T37
def T64 : List W := z17::T29
def T65 : List W := z17::T32
def T66 : List W := w15::T22
def T67 : List W := x29::T29
def T68 : List W := s1::T29
def T69 : List W := r0::T29
def T70 : List W := t0::T29
def T71 : List W := b0::T25
def T72 : List W := b0::T29
def T73 : List W := b0::T32
def T74 : List W := q1::T29
def T75 : List W := m1::T29
def T76 : List W := m0::T29
def T77 : List W := q0::T25
def T78 : List W := q0::T29
def T79 : List W := q0::T30
def T80 : List W := q0::T32
def T81 : List W := j1::T29
def T82 : List W := w0::T29
def T83 : List W := l2::T29
def T84 : List W := g2::T29
def T85 : List W := y1::T29
def T86 : List W := c17::T29
def T87 : List W := f0::T34
def T88 : List W := f0::T36
def T89 : List W := f0::T38
def T90 : List W := f0::T39
def T91 : List W := f0::T40
def T92 : List W := f0::T42
def T93 : List W := f0::T43
def T94 : List W := f0::T44
def T95 : List W := f0::T45
def T96 : List W := f0::T46
def T97 : List W := f0::T47
def T98 : List W := f0::T48
def T99 : List W := f0::T49
def T100 : List W := f0::T50
def T101 : List W := f0::T51
def T102 : List W := f0::T52
def T103 : List W := f0::T53
def T104 : List W := f0::T54
def T105 : List W := f0::T55
def T106 : List W := f0::T56
def T107 : List W := f0::T57
def T108 : List W := d0::T60
def T109 : List W := d0::T61
def T110 : List W := d0::T62
def T111 : List W := d0::T64
def T112 : List W := j2::T72
def T113 : List W := e0::T69
def T114 : List W := e0::T70
def T115 : List W := e0::T71
def T116 : List W := e0::T72
def T117 : List W := e0::T73
def T118 : List W := e0::T78
def T119 : List W := e0::T82
def T120 : List W := e0::T88
def T121 : List W := e0::T101
def T122 : List W := s1::T72
def T123 : List W := b0::T76
def T124 : List W := b0::T78
def T125 : List W := b0::T88
def T126 : List W := b0::T95
def T127 : List W := b0::T102
def T128 : List W := b0::T104
def T129 : List W := l0::T109
def T130 : List W := z0::T109
def T131 : List W := o0::T109
def T132 : List W := d0::T113
def T133 : List W := d0::T114
def T134 : List W := d0::T115
def T135 : List W := d0::T116
def T136 : List W := d0::T117
def T137 : List W := d0::T118
def T138 : List W := d0::T119
def T139 : List W := d0::T121
def T140 : List W := m16::T116
def T141 : List W := e0::w15::T72
def T142 : List W := e0::T122
def T143 : List W := e0::T125
def T144 : List W := e0::T127
abbrev CT := BinaryTree (Nat × List (List W))
def S4_0 : CT := (.node (7,[d0::d2::z17::T18,z17::p14::T29]) (.node (4,[[d0,z17,f0,k9,g0],[d0,b0,a22,n19,g0]]) (.node (1,[[d0,z17,f0,k31,g0],[d0,f0,c0,b30,g0],e0::b0::j29::T18]) (.node (0,[b2::T67,l29::T64,d0::s31::T29]) .nil .nil) (.node (3,[b14::d20::T29,[d0,z17,f0,l31,g0],[d0,q0,v30,c0,i2]]) .nil .nil)) (.node (6,[r14::e0::T28,o0::d0::e0::T17]) (.node (5,[d0::z17::m11::T0,d0::h32::T29,d0::l32::T29,w15::T79]) .nil .nil) .nil)) (.node (10,[d0::s0::T23,d0::d2::g7::T18,d0::d2::T24,d0::e0::r0::T19,d0::e0::s27::T18,d0::m1::q0::T4,[d0,q0,f0,l1,n26],[d0,q0,f0,e28,g0],d0::q0::T19]) (.node (9,[l0::e0::w15::T18]) (.node (8,[[d0,e0,l30,n28,g0],d0::q0::g0::T19]) .nil .nil) .nil) (.node (12,[d0::q0::c0::T19]) (.node (11,[d0::e0::d32::T17,d0::z17::h30::T3,[d0,z17,f0,p28,g0]]) .nil .nil) .nil)))
def S4_1 : CT := (.node (23,[x1::z17::c21::T3,e29::T64]) (.node (18,[f2::d0::T23,d0::e0::z6::T19,[d0,e0,b0,d28,n26],d0::s29::T32,[e0,b0,a22,j15,g0]]) (.node (17,[d0::q0::p23::T18]) (.node (16,[[d0,e0,b0,g0,g32]]) .nil .nil) .nil) (.node (22,[d29::T64,d0::z17::l30::T3]) (.node (21,[x1::t29::T29]) .nil .nil) .nil)) (.node (26,[z0::d0::e0::T19,[e15,e0,b0,g0,m22],[d0,e0,b0,n26,i12],w15::b0::T24]) (.node (25,[d0::e0::v27::T18,d0::q0::s30::T3]) (.node (24,[d0::e0::y0::T19,[d0,e0,n26,y27,k1]]) .nil .nil) .nil) (.node (30,[[d0,z17,f0,g0,x28]]) (.node (29,[[d0,e0,g0,y0,p30]]) .nil .nil) .nil)))
def R4_0 : CT := .node (15,[d0::e0::r0::T16,d0::x29::T25,d0::b0::z29::T20]) S4_0 S4_1
def S4_2 : CT := (.node (40,[d0::p31::T32]) (.node (36,[[d0,e0,n30,s28,g0]]) (.node (34,[t1::e0::b0::T17,u1::d0::q0::T16,[d0,q0,f0,f28,g0],w15::T80,g29::T77]) (.node (33,[d0::e0::q0::T19]) .nil .nil) (.node (35,[r14::e0::T27,f32::f0::n15::T3]) .nil .nil)) (.node (39,[[d0,z17,c0,g0,q22]]) (.node (38,[e29::e0::o30::T3,d0::e0::b0::T17,d0::e0::q0::T16,d0::e0::o6::T17,d0::z17::i30::T3,d0::s29::T29,d0::q0::j30::T3,[e0,b0,a22,n15,g0]]) .nil .nil) .nil)) (.node (44,[[d0,e0,f0,g11,b24]]) (.node (43,[z17::f0::n15::T3]) (.node (42,[d0::e0::w27::T18,[d0,e0,g23,c0,b24],d0::s29::y1::T18,e0::r0::j29::T18]) .nil .nil) .nil) (.node (46,[d0::u29::T32,d0::m32::T29,w15::q0::T26]) (.node (45,[[d0,z17,c0,g0,m22]]) .nil .nil) .nil)))
def S4_3 : CT := (.node (56,[d0::z17::T25]) (.node (51,[[d0,q0,f0,w11,n26],z17::w15::T29]) (.node (50,[l0::e0::z26::T18]) (.node (49,[d0::e0::z3::T19]) .nil .nil) .nil) (.node (54,[u30::z17::T36,x15::T79,d0::t30::z17::T18,[d0,q0,f0,c0,d31],w15::T78]) (.node (53,[i29::T64]) .nil .nil) .nil)) (.node (60,[d0::p31::T29]) (.node (59,[d0::d2::r27::T18,[d0,d2,q0,g0,d28]]) (.node (57,[e0::s1::b0::T17]) .nil .nil) .nil) (.node (63,[l0::d0::e0::T19,[d0,z17,f0,k13,g0]]) (.node (62,[x1::s29::T29,[d0,e0,a22,h28,g0]]) .nil .nil) .nil)))
def R4_1 : CT := .node (48,[d0::e0::b27::T18]) S4_2 S4_3
def R4_2 : CT := .node (31,[z0::d0::e0::T16,[d0,z17,c0,g0,w30]]) R4_0 R4_1
def S4_4 : CT := (.node (72,[[d0,e0,b0,g0,p32],d0::z17::d21::T18,m16::T64,z17::f0::b15::T3]) (.node (68,[l0::d0::e0::T16]) (.node (66,[r14::e0::T35,p27::d0::T21,d0::u29::T29]) (.node (65,[l0::z17::T37,f6::T63]) .nil .nil) (.node (67,[[d0,d2,q0,g0,i12],[d0,z17,f0,g0,r9],e0::l6::T37]) .nil .nil)) (.node (71,[d0::y29::T22,d0::e0::p5::T16]) (.node (69,[d0::k19::T24]) .nil .nil) .nil)) (.node (75,[b28::d0::e0::T19]) (.node (74,[e29::T60,d0::d30::T29]) (.node (73,[[d0,z17,f0,o28,g0]]) .nil .nil) .nil) (.node (77,[o14::l18::T29,[d0,z17,f0,q10,g0]]) (.node (76,[e29::e0::t28::T0,d0::e0::o27::T18,d0::z17::T33]) .nil .nil) .nil)))
def S4_5 : CT := (.node (85,[d0::e0::c32::T16]) (.node (81,[d0::z17::y30::T3,[d0,z17,f0,m28,g0]]) (.node (80,[x1::z17::T25,x31::T61,d0::b0::q0::T19]) (.node (79,[d0::d2::t18::T18,d0::e0::r0::T17]) .nil .nil) .nil) (.node (83,[[d0,e0,f0,g0,j31]]) (.node (82,[x29::T95]) .nil .nil) .nil)) (.node (90,[x1::u29::T29,d0::e0::o5::T16,d0::g31::T29,[d0,q0,g0,d28,k1],e0::h29::T22]) (.node (88,[n16::T64,d0::e0::z26::T18,d0::t31::T29,d0::q0::f0::T19]) (.node (87,[d0::a30::T32]) .nil .nil) .nil) (.node (92,[i14::T64]) (.node (91,[d0::e0::b24::T20]) .nil .nil) .nil)))
def R4_3 : CT := .node (78,[[d0,z17,f0,g11,g0],d0::q31::T29,l32::T86]) S4_4 S4_5
def S4_6 : CT := (.node (102,[d0::e0::q0::T17,z17::i16::T29]) (.node (99,[m29::T62,[d0,e0,f0,g0,i31],t29::T88]) (.node (97,[d0::z17::T31,[d0,z17,f0,g0,x8],z17::v13::T29]) (.node (95,[z0::d0::e0::T17,[d0,s29,f0,g0,c11]]) .nil .nil) .nil) (.node (101,[g15::T64,d0::z17::b22::T3,[d0,z17,f0,r10,g0],e0::k28::w15::T18]) (.node (100,[x15::T64,[d0,e0,a22,g0,y2],[d0,q0,f0,x11,n26],[e0,b0,a22,x13,g0]]) .nil .nil) .nil)) (.node (107,[d0::a30::T29,p14::t29::T29]) (.node (105,[d0::z17::T30,d0::m11::t29::T0]) (.node (103,[d0::z17::T37]) .nil .nil) .nil) (.node (109,[i28::T63,[d0,z17,f0,d11,g0],[d0,z17,f0,c0,a31]]) (.node (108,[d0::g7::T30,d0::T79]) .nil .nil) .nil)))
def S4_7 : CT := (.node (122,[[e0,w1,g0,b24,k1]]) (.node (117,[f5::T63]) (.node (113,[d0::T67]) (.node (112,[l0::e0::i21::T18,l17::T64,d0::z17::k30::T3]) .nil .nil) .nil) (.node (121,[[d0,z17,f0,g0,j9]]) (.node (119,[m29::T61,[z17,f0,c0,g0,q15]]) .nil .nil) .nil)) (.node (125,[d0::z17::T58,s1::q0::T37]) (.node (124,[p6::T63]) (.node (123,[c29::T63,e0::w15::T23,t18::w15::T29]) .nil .nil) .nil) (.node (128,[f2::d0::z17::T18,d0::z17::z30::T3]) (.node (127,[d0::n2::z17::T18,q0::f0::k29::T3]) .nil .nil) .nil)))
def R4_4 : CT := .node (110,[e29::e0::n30::T3]) S4_6 S4_7
def R4_5 : CT := .node (93,[[d0,e0,g0,y0,q30],d0::x29::T32]) R4_3 R4_4
def R4_6 : CT := .node (64,[q14::T64,d0::j32::T29,d0::z17::n22::T3,[d0,z17,f0,j12,g0]]) R4_2 R4_5
def S4_8 : CT := (.node (137,[x1::T67,[b14,e0,f0,g11,g0]]) (.node (134,[d0::T65]) (.node (132,[l0::d0::e0::T17,h31::d0::T29,g29::T78]) (.node (131,[d0::e0::r27::T18]) .nil .nil) (.node (133,[q29::T61,d0::e32::T25]) .nil .nil)) (.node (136,[[d0,z17,f0,g0,l28]]) (.node (135,[b14::e0::T33]) .nil .nil) .nil)) (.node (141,[l0::e0::k17::T18]) (.node (140,[[b14,e0,f0,m28,g0],o0::e0::w15::T18,s29::T88,q0::j29::T29]) (.node (138,[d0::z17::o23::T3]) .nil .nil) .nil) (.node (146,[d0::c30::T29,d0::z17::T26,[d0,z17,f0,r28,g0],[d0,z17,f0,c0,b31],d0::n32::T29,d0::f32::T29,d0::i32::T29]) (.node (143,[[l0,e0,w1,k13,g0],d27::d0::T21]) .nil .nil) .nil)))
def S4_9 : CT := (.node (155,[d0::e0::i27::T18]) (.node (151,[s1::q0::T28]) (.node (150,[[e0,w1,g0,v26,k1]]) (.node (149,[j27::d0::T21]) .nil .nil) .nil) (.node (154,[b1::z17::f0::T7,[d0,e0,b0,g0,y31],T111]) (.node (152,[e29::T62,[d0,z17,f0,c0,w31]]) .nil .nil) .nil)) (.node (158,[x1::T65,j5::T63,l0::a18::T37,d0::z17::y1::T18,d0::z17::T27,d0::w15::T24,z17::m1::T36,z17::f0::w1::T1,z17::T37]) (.node (157,[l0::e0::a22::T7,[d0,e0,f0,e31,k1],d0::r27::T30,d0::q0::g2::T4,z17::d14::T29]) (.node (156,[d0::d2::r29::T18,d0::t29::T25]) .nil .nil) .nil) (.node (160,[z17::w1::T57]) (.node (159,[[s1,q0,f0,u28,g0]]) .nil .nil) .nil)))
def R4_7 : CT := .node (147,[x1::z17::T36]) S4_8 S4_9
def S4_10 : CT := (.node (171,[b14::e0::k30::T3]) (.node (167,[[d0,z17,f0,p9,g0],d0::q0::i2::T20]) (.node (164,[d2::w15::T24]) (.node (162,[b14::T63]) .nil .nil) .nil) (.node (170,[s1::o27::T29]) (.node (168,[u1::e29::T29,u29::T88]) .nil .nil) .nil)) (.node (176,[t30::z17::T36]) (.node (175,[e15::T64,d0::e0::z31::T16]) (.node (172,[x15::e0::T23,e29::T61,[d0,e0,b0,d31,k1],[d0,z17,f0,m12,g0],e0::T66,e0::w15::y6::T18]) .nil .nil) .nil) (.node (178,[x1::T64]) (.node (177,[[d0,e0,f0,c0,e31],d0::t18::T30,[d0,z17,f0,z28,g0],[d0,z17,f0,m10,g0],d15::T64]) .nil .nil) .nil)))
def S4_11 : CT := (.node (187,[u1::T67]) (.node (183,[z17::k17::T29]) (.node (181,[e0::z17::T37]) (.node (180,[d0::m31::T29,[d0,z17,f0,o31,g0],s1::q0::T27]) .nil .nil) .nil) (.node (186,[[d0,q0,f0,g0,d28]]) (.node (184,[d0::e0::a32::T17,d0::z17::a29::T0,e0::b0::n15::T17]) .nil .nil) .nil)) (.node (190,[e0::z26::T37]) (.node (189,[u30::d0::z17::T18,u26::T63,d0::z17::T35,d0::a23::T24,d0::r31::T29]) (.node (188,[d0::f31::T29,[d0,z17,f0,n12,g0]]) .nil .nil) .nil) (.node (194,[o0::d0::e0::T19]) (.node (191,[[d0,z17,f0,g0,i12],e0::w15::c4::T18]) .nil .nil) .nil)))
def R4_8 : CT := .node (179,[d0::u31::T29]) S4_10 S4_11
def R4_9 : CT := .node (161,[d0::f0::e30::T3]) R4_7 R4_8
def S4_12 : CT := (.node (206,[[d0,z17,f0,q9,g0]]) (.node (199,[k32::T61,o0::d0::e0::T16,[d0,z17,f0,w28,g0],z17::f15::T29]) (.node (197,[[d0,e0,b0,g0,o32],[d0,e0,a22,m4,g0],d0::s29::T25]) (.node (196,[[d0,q0,f0,g0,c28]]) .nil .nil) (.node (198,[d0::b32::T32]) .nil .nil)) (.node (202,[j28::e0::w15::T18]) (.node (201,[z17::n14::T29]) .nil .nil) .nil)) (.node (210,[w13::T64]) (.node (209,[c29::e0::T35,z17::h14::T29]) (.node (207,[d0::z17::x30::T3,[d0,z17,f0,y28,g0]]) .nil .nil) .nil) (.node (213,[x15::d2::T24,y15::d0::T24,s0::T66,e0::w15::r0::T18,[e0,w1,c0,b24,m2],w15::m1::q0::T3,w15::T77,w15::T24]) (.node (211,[[d0,z17,f0,g0,c11],z17::l15::T29,s1::q0::T35]) .nil .nil) .nil)))
def S4_13 : CT := (.node (220,[d17::T64,d0::z17::h23::T3]) (.node (217,[d0::x19::T24,d0::z17::T41]) (.node (216,[[d0,z17,f0,c0,c31]]) (.node (215,[d0::f30::T29,[d0,z17,f0,g0,v28],w15::q0::T57,x29::T88]) .nil .nil) .nil) (.node (219,[e29::d20::T29]) (.node (218,[d0::d2::q0::T19,[d0,e0,q0,g0,y31],d0::z17::r22::T3,[d0,z17,f0,d13,g0],d0::b32::T29]) .nil .nil) .nil)) (.node (224,[f29::T64,[e29,e0,f0,s28,g0]]) (.node (222,[o15::T64,[d0,z17,f0,h11,g0]]) (.node (221,[p15::T64,e0::w15::z6::T18]) .nil .nil) .nil) (.node (226,[l0::e0::r30::T3,d0::e0::T23,d0::e0::y6::T19,d0::z17::v31::T3]) (.node (225,[d0::u29::T25,[d0,z17,f0,g0,c13]]) .nil .nil) .nil)))
def R4_10 : CT := .node (214,[l0::T63,o15::c30::T29,d0::e0::a27::T18]) S4_12 S4_13
def S4_14 : CT := (.node (236,[[d0,z17,f0,q28,g0],d0::z17::c21::T18,e0::w15::T24,z17::f0::T37]) (.node (231,[m15::T64,d0::w29::T22,d0::e0::b0::T16,d0::z17::g30::T3,d0::e32::T29,[d0,b0,a22,v29,g0]]) (.node (229,[z0::e0::w15::T18,d0::t29::T28,h29::T78]) (.node (228,[[x31,e0,c0,g0,m22],d0::q0::p21::T18,z17::b0::T37]) .nil .nil) .nil) (.node (234,[d0::t29::T32]) (.node (232,[j16::T64,b14::z19::T29]) .nil .nil) .nil)) (.node (239,[e29::T67]) (.node (238,[o29::T61]) (.node (237,[r14::T63]) .nil .nil) .nil) (.node (242,[d0::e0::l6::T17,d0::r27::T24]) (.node (240,[o14::T64]) .nil .nil) .nil)))
def S4_15 : CT := (.node (250,[p29::T61,[d0,s29,f0,d11,g0],e0::g29::T22,e0::s1::b0::T16]) (.node (247,[z17::w1::T56]) (.node (246,[d0::z17::s21::T3]) (.node (245,[d0::e0::c4::T19,e0::b0::k29::T18]) .nil .nil) .nil) (.node (249,[[d0,z17,f0,l13,g0],n2::z17::T36]) (.node (248,[n29::T61,b29::T64,[d0,z17,f0,n28,g0]]) .nil .nil) .nil)) (.node (254,[d0::t29::T29,w15::q0::T31]) (.node (252,[[d0,z17,f0,n31,g0],e0::w15::z3::T18]) (.node (251,[d0::m20::T24]) .nil .nil) .nil) (.node (256,[b1::T67,z17::T88]) (.node (255,[x29::T102]) .nil .nil) .nil)))
def R4_11 : CT := .node (244,[d0::z17::m30::T3]) S4_14 S4_15
def R4_12 : CT := .node (227,[t1::e0::b0::T16,[e0,w15,g0,y0,k1],z17::T86]) R4_10 R4_11
def R4_13 : CT := .node (195,[[z17,f0,c0,g0,s16]]) R4_9 R4_12
def R4_14 : CT := .node (129,[d0::z17::T28]) R4_6 R4_13
def S5_0 : CT := (.node (11,[d0::r0::T78]) (.node (8,[d0::e0::b0::t21::T3,f8::T109,d0::e0::m24::T29,d0::e0::v5::T29]) (.node (6,[[d0,e0,f0,c0,g0,s7],v6::T109]) (.node (5,[d2::w15::T78,j5::T111]) .nil .nil) .nil) (.node (10,[d0::d2::T24,z1::T111,d0::d2::e0::r0::T18,d0::d2::T77,d0::s0::d2::T22,d0::d2::m1::q0::T3]) .nil .nil)) (.node (14,[d0::z17::T70]) (.node (13,[T141]) (.node (12,[d0::d2::q0::T57]) .nil .nil) .nil) (.node (15,[d0::e0::e8::T29]) .nil .nil)))
def S5_1 : CT := (.node (27,[d0::q0::T84]) (.node (25,[[d0,e0,b0,f0,k13,g0]]) (.node (24,[d0::z17::T84,d0::e0::r8::T29]) (.node (18,[T134,f2::d0::d2::T22]) .nil .nil) .nil) (.node (26,[z0::d0::d2::T21,q14::T116,d0::e0::j6::T29,d0::e0::b0::n22::T3,l0::o0::T62,[d0,e0,b0,f0,j12,g0]]) .nil .nil)) (.node (33,[d0::d2::e0::T24]) (.node (29,[[d0,e0,b0,f0,g0,r9]]) (.node (28,[d0::k19::T59]) .nil .nil) .nil) (.node (34,[T140]) .nil .nil)))
def R5_15 : CT := .node (16,[l0::d0::e0::T41]) S5_0 S5_1
def S5_2 : CT := (.node (43,[[z0,d0,e0,f0,c0,y0]]) (.node (40,[[d0,e0,b0,f0,g11,g0]]) (.node (39,[l0::o14::T61,[d0,e0,b0,f0,q10,g0]]) (.node (38,[d0::e0::b0::T17,d0::e0::b0::T33]) .nil .nil) .nil) (.node (41,[l0::d0::T65]) .nil .nil)) (.node (49,[d0::d2::e0::z3::T18]) (.node (48,[l0::e0::n2::T36]) (.node (46,[l0::o0::T61,m5::b14::T61]) .nil .nil) .nil) (.node (50,[d0::e20::T72,n16::T116]) .nil .nil)))
def S5_3 : CT := (.node (60,[d0::a18::T72,d0::e0::d5::T29]) (.node (56,[d0::z17::T25]) (.node (55,[l0::T120]) (.node (54,[y15::d0::T78,w15::T78,x15::d2::T78]) .nil .nil) .nil) (.node (59,[d0::d2::T79,d0::e0::r0::T25,d0::e0::b0::T31,[d0,e0,b0,f0,g0,x8]]) .nil .nil)) (.node (62,[x15::T116]) (.node (61,[s6::T109,l0::T111,f6::T109]) .nil .nil) (.node (63,[d0::e0::l6::T29,l0::d0::d2::T21,d0::e0::b0::b22::T3,[d0,e0,b0,f0,r10,g0]]) .nil .nil)))
def R5_16 : CT := .node (51,[d0::d2::q0::T31]) S5_2 S5_3
def R5_17 : CT := .node (35,[l0::e0::f0::T37]) R5_15 R5_16
def S5_4 : CT := (.node (70,[z0::e0::w15::T29]) (.node (67,[d0::e0::b0::T30]) (.node (66,[g27::T109]) (.node (65,[d0::e0::b0::T37]) .nil .nil) .nil) (.node (69,[d0::q0::p21::T29,z1::b14::T61]) .nil .nil)) (.node (75,[z0::T108]) (.node (73,[d0::e0::f0::l1::T10]) (.node (71,[[d0,e0,b0,f0,d11,g0]]) .nil .nil) .nil) (.node (76,[d0::z17::T105]) .nil .nil)))
def S5_5 : CT := (.node (84,[T131,e0::s1::b0::T37]) (.node (82,[d0::e0::T77]) (.node (80,[d0::d2::b0::T24]) (.node (78,[r14::T120]) .nil .nil) .nil) (.node (83,[[d0,e0,b0,f0,g0,j9]]) .nil .nil)) (.node (87,[d0::e0::b0::T58]) (.node (86,[d0::e0::n4::T29,[d0,e0,b0,f0,s9,g0]]) .nil .nil) (.node (88,[d0::d2::T80,[d0,q0,f0,c0,g0,q16],d0::e0::o7::T29]) .nil .nil)))
def R5_18 : CT := .node (77,[m5::d0::T68,d0::z17::f0::c21::T3]) S5_4 S5_5
def S5_6 : CT := (.node (97,[d0::z17::x0::T29]) (.node (92,[d0::m20::T78]) (.node (91,[d0::e0::b0::T28]) (.node (90,[f2::d0::T59]) .nil .nil) .nil) (.node (96,[T136]) .nil .nil)) (.node (101,[d0::s1::T80]) (.node (100,[p6::T110,d0::d2::q0::T26]) (.node (98,[b3::T111]) .nil .nil) .nil) (.node (104,[d0::q18::T72,d0::e0::p7::T29]) .nil .nil)))
def S5_7 : CT := (.node (115,[d0::z17::T82]) (.node (112,[l0::T108]) (.node (111,[d0::e0::h3::T29]) (.node (108,[d0::d2::T78,d0::T79,d0::d2::g7::T29,d0::m18::T72,d0::e0::b0::T26,d0::e0::h7::T29]) .nil .nil) .nil) (.node (113,[f5::T109,d0::T67]) .nil .nil)) (.node (117,[p2::T111,d0::e0::T66]) (.node (116,[T135,f2::d0::b0::T30,d0::e0::b0::g2::T4,d0::e0::y6::T29]) .nil .nil) (.node (118,[r14::e0::T102,d0::z17::T68]) .nil .nil)))
def R5_19 : CT := .node (105,[d0::d2::T64]) S5_6 S5_7
def R5_20 : CT := .node (89,[d0::e0::n2::T22]) R5_18 R5_19
def R5_21 : CT := .node (64,[o0::T110]) R5_17 R5_20
def S5_8 : CT := (.node (134,[d0::T65,d0::z17::T75,j5::T110,[d0,e0,b0,g0,k1,g17],[d0,e0,b0,f0,m12,g0]]) (.node (129,[d0::e0::q0::T37,[d0,e0,b0,f0,p9,g0]]) (.node (123,[d2::e0::T66,x1::T111]) (.node (121,[d0::s1::T78]) .nil .nil) .nil) (.node (130,[v1::T111]) .nil .nil)) (.node (138,[h2::T111]) (.node (137,[d0::e0::r0::T32,e15::T116]) (.node (136,[m5::T109,d0::z17::T107]) .nil .nil) .nil) (.node (139,[e0::s1::b0::T27,[d0,e0,b0,f0,m10,g0]]) .nil .nil)))
def S5_9 : CT := (.node (153,[z0::T110,d0::e0::z2::T29,[d0,e0,b0,f0,y8,g0],[d0,e0,b0,f0,g0,i12]]) (.node (151,[d0::e0::q0::T58,[d0,e0,f0,g0,y0,k1],d0::e0::b0::T35]) (.node (150,[d0::o19::T72,[d0,e0,b0,f0,n12,g0]]) (.node (144,[d0::e0::b0::v10::T18]) .nil .nil) .nil) (.node (152,[d0::t30::T64]) .nil .nil)) (.node (156,[i1::T111]) (.node (154,[j5::T109,a0::T111,T111,l0::d0::a18::T29]) .nil .nil) (.node (157,[T132,d0::d2::q0::g2::T3,d0::e0::T65]) .nil .nil)))
def R5_22 : CT := .node (140,[e14::T109]) S5_8 S5_9
def S5_10 : CT := (.node (163,[f6::T120,l0::z17::T88]) (.node (161,[d0::z17::T83]) (.node (160,[d0::e0::T80,d0::h5::T78]) (.node (159,[l0::d0::T63,d0::e0::f18::T29]) .nil .nil) .nil) (.node (162,[d0::e0::t3::T29]) .nil .nil)) (.node (169,[d0::e0::x7::T29]) (.node (168,[[d0,e0,b0,f0,q9,g0]]) (.node (165,[u26::T110,d0::e0::z6::T29]) .nil .nil) .nil) (.node (170,[d0::z17::d21::T29]) .nil .nil)))
def S5_11 : CT := (.node (176,[u1::d0::T78,d0::e0::z3::T32]) (.node (174,[[d0,q0,f0,g0,i2,k1],u14::T109]) (.node (173,[T130,u1::T111,t2::T109,[d0,e0,b0,f0,g0,c11]]) (.node (172,[e0::T66,y15::d0::T59]) .nil .nil) .nil) (.node (175,[d0::e0::f0::n10::T10]) .nil .nil)) (.node (178,[x1::T64]) (.node (177,[d0::d2::e0::T23,d0::e0::T64,k27::T109,d0::d2::t18::T29]) .nil .nil) (.node (179,[d0::e0::b0::T41]) .nil .nil)))
def R5_23 : CT := .node (171,[T139]) S5_10 S5_11
def R5_24 : CT := .node (158,[b14::T109]) R5_22 R5_23
def S5_12 : CT := (.node (187,[[d0,e0,b0,f0,g0,c13]]) (.node (184,[o15::T116,[d0,e0,b0,f0,h11,g0]]) (.node (183,[l0::d0::e0::n2::T18]) (.node (182,[d0::e0::b0::h23::T3,d17::T116]) .nil .nil) .nil) (.node (185,[b8::T109]) .nil .nil)) (.node (194,[o0::d0::d2::T21,d0::q0::T104]) (.node (190,[l0::T110]) (.node (189,[e0::b0::T86]) .nil .nil) .nil) (.node (195,[u1::s1::T78]) .nil .nil)))
def S5_13 : CT := (.node (208,[d0::e0::b0::s21::T3]) (.node (202,[o14::T116]) (.node (201,[d0::z17::T88]) (.node (200,[d0::e0::i5::T29]) .nil .nil) .nil) (.node (203,[x1::l0::e0::T36,z4::T109]) .nil .nil)) (.node (211,[[d0,e0,b0,f0,l13,g0]]) (.node (210,[T129,d0::m20::T59]) .nil .nil) (.node (213,[d0::e0::p5::T29]) .nil .nil)))
def R5_25 : CT := .node (196,[d0::j2::T78,d0::e0::z3::T29]) S5_12 S5_13
def S5_14 : CT := (.node (225,[d0::n2::T64]) (.node (223,[s1::q0::T88,[d0,e0,b0,f0,k9,g0]]) (.node (222,[p6::T120]) (.node (216,[r5::T111]) .nil .nil) .nil) (.node (224,[d0::e0::b0::m11::T0]) .nil .nil)) (.node (231,[d0::e0::b0::T16]) (.node (227,[[d0,e0,b0,a22,n1,g0]]) (.node (226,[d0::d2::T59,t7::T109,d0::e0::T23]) .nil .nil) .nil) (.node (232,[d0::z17::T92]) .nil .nil)))
def S5_15 : CT := (.node (244,[h6::T111]) (.node (242,[b1::T111]) (.node (241,[d0::z17::T102]) (.node (234,[x1::l0::T61]) .nil .nil) .nil) (.node (243,[d0::e0::q0::T41,o0::T108,[d0,e0,f0,g0,k1,s7]]) .nil .nil)) (.node (252,[d0::z17::T81]) (.node (249,[d0::e0::t18::T29]) .nil .nil) (.node (256,[z17::T88,j5::T120,d0::z17::T85]) .nil .nil)))
def R5_26 : CT := .node (233,[r14::T109,d0::e0::b0::p23::T18]) S5_14 S5_15
def R5_27 : CT := .node (214,[l0::T63,l0::d0::e0::y1::T18,l0::d0::e0::T27]) R5_25 R5_26
def R5_28 : CT := .node (180,[T137,d0::e0::b0::r22::T3,[d0,e0,b0,f0,d13,g0]]) R5_24 R5_27
def R5_29 : CT := .node (120,[p6::T109,d0::e0::b0::T27,d0::e0::b0::y1::T18]) R5_21 R5_28
def S6_0 : CT := (.node (8,[j5::T132,l0::d0::e0::T94,g15::T135,o0::d0::e0::p1::T29,d0::e0::r19::T72,d0::e0::p3::T72,d0::e0::r0::T76,[d0,e0,b0,f0,c0,r25,g0],[d0,e0,b0,f0,c0,g0,b26],d0::e0::y1::e6::T29,f8::T109,d0::e0::m24::T29,d0::e0::v5::T29,d0::e0::b0::t21::T3]) (.node (4,[z0::b1::T109,o0::d0::e0::T74,d0::e0::b0::v13::T29,d0::e0::b0::f0::g24::T3]) (.node (2,[h2::T134,b1::T139,d0::e0::n2::b0::T38,d0::e0::q20::T72,d0::e0::n0::T73,d0::e0::r0::T85,d0::e0::b0::m25::T29]) (.node (1,[e24::T135,[d0,e0,n2,b0,f0,c0,m2],d0::e0::b0::r22::T29,d0::e0::b0::r22::T42,d0::e0::b0::f0::q21::T3,d0::e0::b0::f0::n13::T3,d0::e0::b0::T99,d0::e0::q0::T92,[d0,e0,f0,c0,g0,y0,a2],[d0,e0,b0,c0,g0,q22]]) (.node (0,[l0::d0::T120,d0::e0::b0::f0::T41,d0::e0::b0::e2::T56]) .nil .nil) .nil) (.node (3,[f2::d0::e0::b0::T38,l0::T136,z0::d0::e0::T102,b2::T139,d0::e0::j0::T72,d0::e0::b0::h23::T29]) .nil .nil)) (.node (6,[t7::d0::e0::T104,o0::d0::e0::T105,d0::y7::T121,d0::e0::z12::T72,d0::e0::r7::T72,d0::e0::b0::f0::s24::T3,[d0,e0,b0,f0,c0,u7,g0],[d0,e0,b0,f0,c0,g0,m23],d0::e0::q0::f0::c8::T3,d0::e0::f0::o2::q8::T3,v6::T109,[d0,e0,f0,c0,g0,s7]]) (.node (5,[z0::b2::T109,a14::T135,o15::e0::b0::T92,d0::e0::b0::y19::T29,d0::e0::b0::f0::r11::T3,d0::e0::b0::T103,e0::b0::f0::n15::T3]) .nil .nil) (.node (7,[x15::T135,d0::e0::b0::n22::T43,d0::e0::b0::f0::b12::T3,d0::b0::q0::T104,[d0,e0,b0,c0,g0,m22]]) .nil .nil))) (.node (12,[t4::T135,b2::T137,[d0,e0,b0,f0,c0,x13,g0],[d0,e0,b0,f0,c0,g0,a8],[d0,e0,b0,f0,c0,g0,q4],[d0,e0,b0,f0,g0,k1,u10],d0::e0::j1::T101]) (.node (10,[r16::T135,h0::T131,d0::d2::e0::b0::T31,d0::e0::b0::u9::T29,d0::e0::b0::f0::d1::T18,[d0,e0,b0,f0,c0,g0,t23],d0::e0::q0::T102]) (.node (9,[b5::T129,v3::T135,d0::j2::T124,d0::e0::j0::T96,d0::e0::z3::T72,d0::e0::b0::i16::T29,d0::e0::b0::T89,d0::e0::b0::f0::o2::T1]) .nil .nil) (.node (11,[b1::T137,d0::s0::r0::T72,d0::e0::f0::k0::T53,d0::r0::T78]) .nil .nil)) (.node (14,[v0::d0::l18::T72,z0::d0::e0::T81,e1::T132,z16::T135,f17::T135,d0::e0::w23::T72,d0::e0::b0::h22::T29,d0::e0::b0::f0::w5::T3]) (.node (13,[m5::T137,z1::T132,x15::d2::T116,y15::T135,d0::e0::i5::T72,[d0,e0,b0,f0,c0,g0,z24],T141]) .nil .nil) (.node (15,[r5::T129,f8::d0::e0::T83,n11::T135,[v1,d0,e0,b0,f0,q10,g0],d0::e0::r8::T90,d0::e0::b0::g8::T29,d0::e0::b0::d23::T29,d0::e0::b0::f0::s8::T3,d0::e0::e8::T29,d0::e0::f0::q8::T3]) .nil .nil))))
def S6_1 : CT := (.node (24,[l0::d0::e0::n2::T29,z0::d0::e0::T76,d0::r13::T116,d0::e0::k25::T72,[d0,e0,b0,f0,c0,c24,g0],[d0,e0,b0,f0,c0,g0,g20],d0::e0::r8::T29]) (.node (20,[l7::T135,i1::T134,d0::e0::p1::T73,d0::e0::b0::s12::T29,d0::e0::b0::T91,[d0,e0,b0,f0,c0,g0,y12]]) (.node (18,[a0::T134,h2::T140,z0::d0::e0::T85,d0::d2::e0::b0::T30,d0::e0::p26::T72,d0::e0::b0::a13::T29,[d0,e0,b0,y1,f0,g0,c11],[d0,e0,b0,f0,c0,g0,a4],[d0,e0,b0,f0,g0,o1,k1],d0::e0::q0::f0::c7::T3,T134]) (.node (17,[l0::d0::s0::T61,d0::x19::T116,d0::e0::d19::T72,d0::e0::r0::T70,d0::e0::b0::f0::h1::T14]) .nil .nil) (.node (19,[n5::T135,z1::d0::d20::T72,l17::T135,[d0,e0,p1,b0,f0,h1,g0],d0::e0::b0::k5::T29,[d0,e0,b0,f0,c0,g0,p25]]) .nil .nil)) (.node (22,[v0::d0::e0::b0::T34,h0::T136,l0::d0::e0::T106,z0::d0::e0::f0::w9::T3,r1::T134,d0::e0::n0::T72,d0::e0::b0::f0::l1::T6,[d0,e0,b0,f0,c0,w24,g0],[d0,e0,b0,f0,c0,g0,q12],d0::e0::m0::T101,d0::e0::l2::e8::T29]) (.node (21,[[b1,d0,e0,b0,f0,k0,g0],d0::e0::j13::T72,d0::e0::b0::w7::T29,d0::e0::q0::T81]) .nil .nil) (.node (23,[l0::T135,b18::T135,[b1,d0,e0,b0,f0,n1,g0],[d0,e0,b0,g2,f0,g0,i12],d0::e0::b0::j21::T29,[d0,e0,b0,f0,c0,g0,v25],d0::e0::f0::v21::T51,d0::b0::f0::e2::T54]) .nil .nil))) (.node (28,[e1::T139,d0::k19::T115,d0::e0::b0::p21::T29,d0::e0::b0::s22::T29,d0::e0::b0::f0::a16::T3,d0::e0::b0::f0::j12::T3,[d0,e0,b0,f0,c0,g0,y16]]) (.node (26,[t1::e0::T126,k15::T135,d0::e0::p5::T72,[d0,e0,b0,f0,c0,g0,q15],q14::T116,d0::e0::j6::T29,d0::e0::b0::n22::T3,[d0,e0,b0,f0,j12,g0]]) (.node (25,[f2::T129,m13::T135,[l0,d0,e0,f0,c0,g0,b24],t1::T131,d0::j2::b0::T89,[d0,e0,n2,b0,f0,l13,g0],d0::e0::j7::T72,d0::e0::r0::T101,d0::e0::b0::l2::T25,d0::e0::b0::f0::r23::T3,d0::e0::q0::T85,[d0,e0,b0,f0,k13,g0]]) .nil .nil) (.node (27,[p6::T129,z0::T132,z1::T139,o0::d0::e0::x0::T29,d0::s0::b0::T84,d0::e0::r0::T84,[d0,e0,b0,f0,c0,k13,g0],d0::q0::T84]) .nil .nil)) (.node (30,[a11::T136,z0::e1::T109,u5::T135,d0::e0::b0::w10::T29,d0::e0::b0::f0::j19::T3,d0::e0::T126,[d0,e0,b0,f0,c0,u17,g0],[d0,e0,b0,f0,c0,g0,i17],d0::e0::f0::c0::c1::T10]) (.node (29,[l0::d0::e0::T96,z0::z1::T109,e3::T135,o0::d0::e0::f0::i21::T3,d0::e0::x4::T72,[d0,e0,x0,b0,f0,s9,g0],d0::e0::b0::f0::s21::T3,[d0,e0,b0,f0,g0,r9]]) .nil .nil) (.node (31,[d12::T134,l0::d0::e0::T92,d0::e0::l24::T72,d0::e0::t0::T101,[d0,e0,b0,f0,c0,z8,g0],[d0,e0,b0,f0,c0,g0,r9],d0::e0::m0::T78]) .nil .nil))))
def R6_30 : CT := .node (16,[b4::T136,z4::T135,d0::e0::r0::T98,d0::e0::b0::q1::T32,d0::e0::b0::m9::T29,[d0,e0,b0,f0,c0,g0,n20],d0::e0::y1::T101]) S6_0 S6_1
def S6_2 : CT := (.node (40,[l0::d0::e0::T102,i11::T135,[z1,d0,e0,b0,f0,h11,g0],d0::e0::p1::T72,d0::e0::t0::T78,d0::e0::b0::f23::T29,d0::e0::b0::f0::g1::T14,d0::e0::m21::T78,[d0,e0,b0,f0,g11,g0]]) (.node (36,[b4::T135,z1::T137,y14::T135,d0::e0::x3::T72,d0::e0::b0::T74]) (.node (34,[j8::T130,o16::T135,h2::n16::T116,d0::e0::r0::T78,d0::e0::b0::f0::f10::T3,T140]) (.node (33,[z0::T133,d0::e0::h20::T72,d0::e0::v4::T72,[d0,e0,f0,c0,c2,u6,g0]]) .nil .nil) (.node (35,[f2::d0::b0::T84,b14::T137,o0::d0::d2::T61,[d0,e0,b0,f0,l1,g0,t25],[d0,e0,f0,c0,w2,g0]]) .nil .nil)) (.node (38,[n17::T135,z1::d0::e0::b0::h23::T3,h16::T135,f20::T135,w14::T135,d0::e0::b0::z21::T29,[d0,e0,b0,f0,c0,n9,g0],d0::e0::b0::T105,d0::e0::w0::T87,d0::e0::b0::T33]) (.node (37,[v0::T131,h13::T134,n3::T135,e1::T137,t1::T136,u1::T134,[b2,d0,e0,b0,f0,c0,a2],[d0,e0,b0,f0,c0,g0,n24]]) .nil .nil) (.node (39,[t7::T135,s10::T135,o0::T144,[v1,d0,e0,b0,f0,r10,g0],d0::f1::T115,d0::e0::x0::T73,d0::e0::b0::f0::c21::T3,d0::e0::q0::T98,[d0,e0,b0,f0,q10,g0]]) .nil .nil))) (.node (44,[z0::u14::T109,d0::e0::j0::T69,d0::e0::b0::v20::T29]) (.node (42,[h0::T135,l0::b2::T109,z15::T135,d0::e0::p1::b0::f0::T6,d0::e0::r0::T99,[d0,e0,b0,f0,c0,g11,g0]]) (.node (41,[l0::b1::T109,z0::T139,b2::o0::T116,d0::e0::b0::t19::T29,d0::e0::b0::f0::m26::T3,[d0,e0,b0,f0,c0,q10,g0],d0::e0::g2::T101]) .nil .nil) (.node (43,[h6::T129,p0::T131,[z0,d0,e0,b0,f0,a1,c0],z0::d0::e0::T84,d0::e0::b0::f0::w22::T3,d0::e0::b0::f0::w25::T3,d0::e0::q1::y4::T29,[d0,e0,f0,c0,g0,i2,s7],[z0,d0,e0,f0,c0,y0]]) .nil .nil)) (.node (46,[x1::e0::n0::T72,r14::T135,d0::e0::r0::T103,[d0,e0,b0,f0,c0,g0,i8],l0::o0::T61]) (.node (45,[o0::T138,d0::e0::b0::o5::T29,d0::e0::b0::h26::T29,d0::e0::b0::f0::g21::T3]) .nil .nil) (.node (47,[x1::l0::T116,r18::T135,[e1,d0,e0,b0,f0,k0,g0],d0::d2::T117,d0::q18::x0::T72,d0::e0::z7::T72,[d0,e0,b0,f0,c0,g0,f25],[d0,e0,b0,f0,c0,g0,q16],d0::b0::p18::T29]) .nil .nil))))
def S6_3 : CT := (.node (56,[o0::T134,d0::e0::f0::c0::c2::T10]) (.node (52,[d0::e0::b0::b13::T29,[d0,e0,b0,f0,c0,y10,g0],[d0,e0,b0,f0,c0,g0,x25]]) (.node (50,[a11::T135,z0::T137,b17::T135,b2::T143,d0::e0::r0::T89,d0::e0::q0::T84,n16::T116,d0::e20::T72]) (.node (49,[v0::T136,q11::T135,[e1,d0,e0,b0,f0,n1,g0],d0::e0::a26::T72,d0::e0::l3::T72,d0::e0::b0::f0::u0::T1,d0::b0::f0::n1::n19::T3,e0::s1::T126]) .nil .nil) (.node (51,[d4::T134,l0::d0::e0::T81,d0::m20::T116,d0::e0::e9::T72,[d0,e0,b0,f0,c0,o11,g0],[d0,e0,b0,f0,c0,g0,f9]]) .nil .nil)) (.node (54,[x1::d0::e0::b0::T36,t16::T135,d0::e0::b0::m11::f0::T11,d0::e0::b0::q2::T29,[d0,e0,b0,f0,c0,s14,g0],[d0,e0,f0,c0,g0,y0,m6]]) (.node (53,[x10::T134,x1::T131,t1::u1::d0::T72,d0::e0::b0::a6::T29,d0::e0::b0::f0::a15::T3,[d0,e0,b0,f0,c0,g0,s18],[d0,e0,b0,f0,c0,g0,k3]]) .nil .nil) (.node (55,[z5::T129,p0::T136,l0::d0::e0::T85,d0::e0::f4::T71,d0::e0::v5::T88,d0::e0::b0::f0::w21::T3,d0::e0::b0::f0::l1::T13,d0::e0::b0::f0::j10::T3,l0::T120]) .nil .nil))) (.node (60,[b3::T135,z0::d0::e0::j0::T29,o0::v1::T109,d0::h19::T117,d0::e0::r17::T72,d0::e0::s1::T73,d0::e0::b0::c18::T29,[d0,e0,f0,c0,g0,y0,i0],d0::a18::T72,d0::e0::d5::T29]) (.node (58,[z0::d0::e0::T99,d0::e0::d9::T72,d0::e0::j0::T101]) (.node (57,[t1::T135,d0::j2::T115,d0::e0::x14::T72,d0::e0::b0::t15::T29,d0::e0::b0::w0::T32,d0::e0::b0::f0::e4::T3,d0::e0::b0::f0::b19::T3]) .nil .nil) (.node (59,[y11::T135,[o0,d0,e0,f0,c0,i24,g0],d0::d2::e0::b0::T26,d0::e0::x0::T72,d0::e0::v2::T72,[d0,e0,n0,b0,f0,y8,g0],d0::e0::b0::f0::e23::T3,d0::e0::r0::T25,d0::e0::b0::T31,[d0,e0,b0,f0,g0,x8],[d0,e0,f0,c0,g0,h24]]) .nil .nil)) (.node (62,[z0::d0::e0::T103,d0::e0::t18::T72,[d0,e0,b0,f0,c0,t8,g0],x15::T116]) (.node (61,[d7::T135,v0::d0::m18::T72,j5::T129,l0::d0::e0::T76,[z1,d0,e0,b0,f0,c0,a2],r1::d0::T122,b1::d0::e0::b0::f0::T7,v1::d0::e0::b0::T36,d0::e0::v19::T72,d0::e0::r0::T91,d0::e0::b0::f0::i21::T3,d0::e0::b0::f0::c0::T5,[d0,e0,b0,f0,c0,g0,j24],[d0,e0,b0,f0,c0,g0,x8],l0::T111,f6::T109,s6::T109,d0::l18::T72]) .nil .nil) (.node (63,[v7::T135,d0::e0::n0::T69,d0::e0::b0::f0::v12::T3,[d0,e0,b0,f0,c0,g0,e22],e0::b0::y1::T88,d0::e0::l6::T29,d0::e0::b0::b22::T3,[d0,e0,b0,f0,r10,g0]]) .nil .nil))))
def R6_31 : CT := .node (48,[f11::T135,o0::d0::e0::T68,d0::e0::u24::T72,d0::e0::b0::h18::T29,[d0,e0,b0,f0,c0,y25,g0],d0::e0::q0::T101,e0::b0::f0::w1::T52]) S6_2 S6_3
def R6_32 : CT := .node (32,[t2::d0::e0::T98,z0::d0::e0::T98,e5::T131,d0::e0::b0::v22::T29,d0::e0::b0::f0::l1::T9,[d0,e0,b0,f0,c0,g0,u10]]) R6_30 R6_31
def S6_4 : CT := (.node (72,[h2::d0::e0::o7::T29,v1::T136,d0::e0::b0::v17::T29,[d0,e0,b0,f0,c0,b9,g0]]) (.node (68,[h2::T131,r1::d0::e0::c5::T29,d0::e0::h8::T72,d0::e0::b0::w0::T56]) (.node (66,[d16::T135,l0::z1::T109,z0::d0::e0::T89,o0::d0::e0::T107,d0::e0::j7::T69,d0::e0::b0::a24::T29]) (.node (65,[x1::T136,o0::d0::e0::T93,d0::e0::b0::m1::T36,d0::e0::b0::f0::w1::T1,d0::e0::b0::f0::r10::T3,[d0,e0,b0,f0,c0,g0,n26],[d0,e0,b0,f0,c0,g0,a21],d0::e0::u9::T101,d0::e0::q0::T99,d0::e0::b0::T37]) .nil .nil) (.node (67,[x6::T135,l0::e1::T109,d0::d2::T116,d0::d2::e0::y6::T29,d0::e0::j0::T78,d0::e0::z2::T95,d0::e0::b0::f0::a3::T3,[d0,e0,b0,f0,c0,c26,g0],[d0,e0,b0,f0,g0,i15,k1],d0::e0::b0::w1::T57,[d0,e0,f0,c0,g0,y0,q4],d0::e0::b0::T30,[d0,e0,f0,c0,g0,y2]]) .nil .nil)) (.node (70,[r3::T135,l0::T133,d0::e0::y9::T72,d0::e0::n2::b0::w0::T3,d0::e0::b0::p18::T29]) (.node (69,[v0::T135,t4::T130,l0::d0::e0::T98,d0::e0::r0::p21::T29,d0::e0::b0::k14::T29,d0::e0::q0::T103]) .nil .nil) (.node (71,[d0::e0::r0::T95,[d0,e0,b0,f0,d11,g0]]) .nil .nil))) (.node (76,[i1::d0::b0::T93,v6::T135,d0::e0::b0::m1::T32,[d0,e0,b0,f0,c0,g0,s7]]) (.node (74,[d0::e0::b0::p23::T29]) (.node (73,[d0::e20::T116,[d0,e0,b0,f0,l1,a1,g0],d0::e0::b0::f0::d11::T3,d0::e0::q0::T89,d0::e0::f0::l1::T10]) .nil .nil) (.node (75,[p0::T135,o0::d0::e0::T90,d0::j18::T116,d0::e0::f0::l1::T51,z0::T108]) .nil .nil)) (.node (78,[n3::T132,l0::T139,f8::T135,d0::e0::m24::T72,d0::e0::l5::T72,[d0,e0,r0,f0,c0,g0,n24],d0::e0::v5::T72,d0::b0::f0::h1::T47]) (.node (77,[z0::d0::e0::T91,f5::d0::e0::T68,m5::t1::T109,d0::e0::n0::T101,[d0,e0,j0,b0,f0,k0,g0],d0::e0::r0::T74,d0::e0::b0::m7::T29,d0::e0::b0::T82,d0::e0::b0::f0::h1::T18]) .nil .nil) (.node (79,[x2::T135,p2::T135,z0::d0::e0::n0::T29,d0::e0::r0::T105,d0::e0::b0::f0::l22::T3,[d0,e0,b0,f0,c0,g0,q22],[d0,e0,b0,n1,c0,g0,q22]]) .nil .nil))))
def S6_5 : CT := (.node (88,[q7::T135,h2::d0::e0::p7::T29,r1::T131,o0::d0::e0::T97,d0::e0::z7::T69,d0::e0::b0::f0::s9::T3,[d0,e0,b0,f0,c0,g0,x23],d0::e0::o7::T29]) (.node (84,[a0::T131,h2::d0::e0::b0::o23::T3,s19::T135,l0::d0::e0::T64,d0::d15::T116,d0::e0::l18::T72,d0::e0::b6::T72,[d0,e0,b0,f0,c0,u23,g0],d0::e0::q0::T91,T131]) (.node (82,[l12::T135,e15::T135,d0::s0::T115,d0::e0::b0::d24::T29,d0::e0::T77]) (.node (81,[x1::t1::T116,d0::e0::p1::T69,d0::r0::T124]) .nil .nil) (.node (83,[h0::T132,d0::a18::T116,d0::e0::h4::T72,[d0,e0,t0,b0,f0,k9,g0],d0::e0::b0::g5::T29,d0::e0::b0::c16::T29,d0::e0::b0::f0::z10::T3,[d0,e0,b0,f0,c0,a17,g0],d0::e0::w0::T96,e0::b0::f0::n1::n15::T3,[d0,e0,b0,f0,g0,j9]]) .nil .nil)) (.node (86,[i1::T131,d0::e0::r15::T72,d0::e0::n0::T78,d0::e0::b0::t21::T29,d0::e0::n4::T29,[d0,e0,b0,f0,s9,g0]]) (.node (85,[x1::T135,w19::T135,d0::e0::b0::e8::T29,d0::e0::b0::f0::q8::T3,d0::e0::b0::f0::o9::T3,[d0,e0,b0,f0,c0,g0,j9],[d0,e0,b0,f0,c0,g0,m22],d0::e0::f0::d1::T51]) .nil .nil) (.node (87,[l0::T137,z0::d0::e0::T95,e1::d0::e0::b0::f0::T7,d0::e0::b0::m1::T56,d0::e0::b0::b20::T29,d0::e0::b0::f0::o2::T18,d0::e0::b0::f0::l1::T15,[d0,e0,b0,f0,c0,g0,i15],d0::e0::b0::T58]) .nil .nil))) (.node (92,[f2::d0::e0::b0::T57,[b2,d0,e0,b0,f0,c0,c2],v1::T135,[d0,e0,r0,f0,c0,g0,f9],[d0,e0,b0,f0,c0,v9,g0]]) (.node (90,[f2::d0::e0::b0::m1::T3,f2::T134,r4::T135,d0::e0::k17::T72,d0::e0::l3::T69,[d0,e0,b0,w0,f0,p9,g0],d0::e0::b0::f0::t9::T3,f2::d0::T59]) (.node (89,[h0::T133,d0::e0::n2::b0::m1::T3,d0::e0::n2::T71,[d0,e0,b0,f0,l1,j15,g0],d0::e0::b0::c0::T58,d0::e0::n2::T22]) .nil .nil) (.node (91,[b1::d0::e0::b0::f0::T12,o0::d0::e0::T83,d0::t17::T116,d0::e0::n2::b0::T57,[d0,e0,b0,f0,c0,i24,g0],d0::e0::q1::T101,d0::e0::b0::T28]) .nil .nil)) (.node (94,[d0::e0::r8::T72,[d0,e0,b0,f0,l1,k0,g0],d0::e0::q0::T95,d0::s1::T128]) (.node (93,[z0::d0::e0::T74,d0::e0::b0::f0::b10::T3,d0::e0::b0::f0::j11::T3,d0::e0::b0::f0::v14::T3,[d0,e0,b0,f0,c0,g0,y21],[d0,e0,f0,c0,g0,y0,o1]]) .nil .nil) (.node (95,[c10::T135,j5::t1::T109,l0::d0::e0::T99,z0::d0::e0::T105,d0::e0::p1::T101,d0::e0::l24::T78]) .nil .nil))))
def R6_33 : CT := .node (80,[h2::T136,t7::T132,l0::T130,l0::d0::e0::T84,d0::h19::T116,d0::T142]) S6_4 S6_5
def S6_6 : CT := (.node (104,[x1::T142,d0::e0::p1::T78,d0::e0::b0::n22::T29,d0::q18::T72,d0::e0::p7::T29]) (.node (100,[h2::T135,w12::T135,r1::T136,d0::e0::n2::b0::T39,d0::e0::x0::T69,d0::e0::b0::s5::T29,d0::e0::b0::n18::T29,d0::e0::b0::f0::g1::T18,d0::e0::q1::T78,d0::e0::b0::o23::T3]) (.node (98,[i1::T136,t1::T132,o0::d0::e0::T100,s13::T135,[d0,e0,b0,f0,c0,g0,n25],d0::e0::b0::T107,d0::e0::b0::o2::T56]) (.node (97,[[i1,d0,e0,b0,f0,h1,g0],h0::T139,l0::d0::e0::j0::T29,z0::d0::e0::p1::T29,[o0,d0,e0,f0,c0,g0,h24],d0::e0::b0::T93,[d0,e0,b0,f0,c0,a10,g0],d0::b0::q0::T84]) .nil .nil) (.node (99,[h0::T130,l0::d0::e0::T103,s6::T131,d0::e0::b0::c3::T29,d0::e0::b0::f0::f13::T3]) .nil .nil)) (.node (102,[d7::T132,r18::T139,d0::e0::b0::f0::i9::T3,[d0,e0,b0,f0,c0,u12,g0],[d0,e0,b0,f0,c0,k24,g0],[d0,e0,b0,f0,c0,g0,s16],d0::e0::q0::T105]) (.node (101,[r14::T139,[d0,e0,f0,c0,g0,y0,i8]]) .nil .nil) (.node (103,[l0::d0::e0::T89,u1::T131,d0::e0::b0::l2::T32]) .nil .nil))) (.node (108,[d0::s0::d2::T72,d0::d2::T113,d0::e0::b0::n14::T29,[d0,e0,f0,c0,g0,s18,y0],d0::d2::T78,d0::m18::T72,d0::e0::h7::T29,d0::e0::b0::T26]) (.node (106,[h0::T137,b1::T134,d0::e0::b0::f15::T29,[d0,e0,b0,f0,c0,g0,j20]]) (.node (105,[o0::d0::f1::T61,d0::e0::r0::d14::T29,d0::e0::b0::f0::l1::T11,d0::e0::b0::f0::f12::T3,[d0,e0,b0,f0,c0,w2,g0]]) .nil .nil) (.node (107,[k6::T131,b2::T134,h15::T136,d0::e0::b0::o26::T29,d0::e0::b0::T90,[d0,e0,b0,f0,c0,v23,g0]]) .nil .nil)) (.node (110,[v0::T132,d0::e0::b0::f0::x11::T3,d0::e0::b0::f0::k2::T18]) (.node (109,[x1::d0::e0::b0::y1::T3,d0::e0::f0::c0::s14::T10,e0::b0::m0::T102]) .nil .nil) (.node (111,[b2::e0::T123,f16::T135,d0::e0::h3::T29]) .nil .nil))))
def S6_7 : CT := (.node (120,[v7::T130,i1::d0::e0::b0::f0::T6,r1::T135,d0::e0::b0::m1::y1::T3,d0::e0::b0::y1::T25,d0::e0::b0::T97,p6::T109,d0::e0::b0::y1::T18,d0::e0::b0::T27]) (.node (116,[a0::T135,v0::T133,h2::d0::T112,[h2,d0,e0,b0,f0,c0,k2],x1::v1::T116,f2::d0::d2::T72,p0::d0::s0::T72,p0::T132,i1::d0::f1::T72,h0::d0::e0::j0::T29,[h0,d0,e0,b0,f0,k0,g0],l0::o0::T116,l0::d0::e0::n0::T29,z0::d0::e0::x0::T29,z1::b2::T116,[z1,d0,e0,b0,f0,c0,c2],e1::b1::T116,t1::r1::T116,u1::r1::d0::T72,[b1,d0,e0,b0,f0,d1,g0],v1::d0::e0::b0::y1::T3,[d0,f1,e0,b0,f0,h1,g0],d0::z18::T116,d0::a7::T116,d0::d2::e0::z6::T29,d0::d2::e0::b0::g2::T3,[d0,e0,p1,b0,f0,n1,g0],d0::e0::n2::b0::l2::T3,[d0,e0,x0,b0,f0,a1,c0],d0::e0::t0::b0::w0::T3,[d0,e0,b0,q1,f0,n1,c0],d0::e0::b0::m1::j1::T3,d0::e0::b0::h14::T29,d0::e0::b0::j1::T25,[d0,e0,b0,l2,f0,o2,c0],d0::e0::b0::f0::T33,T135,d0::e0::y6::T29,d0::e0::f0::o6::T3]) (.node (114,[h2::d0::T128,l0::d0::e0::T91,z0::t1::T109,z1::T144,y18::T135,d0::t14::T116,[d0,e0,p1,b0,f0,k0,g0],d0::e0::x0::T101,d0::e0::b0::l2::T56,d0::e0::b0::f0::y20::T3,d0::e0::b0::f0::n1::T14,[d0,e0,b0,f0,c0,g0,s11],[d0,e0,b0,f0,g0,i19,k1]]) (.node (113,[[z0,d0,e0,b0,f0,c0,y0],g14::T135,d0::e0::b0::f0::c9::T3,d0::b0::g2::T89,f5::T109]) .nil .nil) (.node (115,[e1::T144,u1::T136,o0::d0::e0::T87,o0::e0::n0::T72,d0::e0::e9::T78,d0::e0::f0::c4::T18]) .nil .nil)) (.node (118,[[h2,d0,e0,b0,f0,m12,g0],i1::T135,h0::d0::e0::T103,[l0,d0,e0,f0,c0,c24,g0],b1::e0::b0::T98,d0::f1::b0::T97,d0::e0::r0::T82,d0::e0::b0::l15::T29,d0::e0::b0::j1::T57,[d0,e0,b0,f0,n1,c0,o1],d0::e0::b0::f0::b25::T3,[d0,e0,f0,c0,g0,b24]]) (.node (117,[e1::b2::T116,e1::d0::e0::b0::f0::T12,w13::T135,d0::f1::T117,[d0,e0,q0,f0,c0,g0,k3],d0::e0::f0::c0::c4::T18,e0::b0::f0::c0::c1::T11]) .nil .nil) (.node (119,[z0::d0::e0::t18::T29,b2::e0::b0::T98,d0::e0::h5::T72]) .nil .nil))) (.node (124,[f7::T135,v0::T139,l0::d0::e0::T95,z0::d0::d2::T61,d0::v11::T116,d0::e0::t5::T72,e0::n0::T125,e0::b0::w0::n14::T29]) (.node (122,[b1::d0::e0::b0::q1::T0,d0::d2::T121,d0::e0::d9::T78,d0::e0::b0::y1::T57,d0::e0::b0::f0::n10::T3]) (.node (121,[f3::T135,t1::T137,o0::d0::e0::T104,d0::s0::T122,d0::u19::T116,d0::e0::n23::T72,d0::e0::s1::T69,d0::s1::T78]) .nil .nil) (.node (123,[y17::T135,z4::d0::e0::T74,a5::T135,v16::T135,o0::d0::j2::T61,d0::e0::x0::T78,d0::e0::b0::x22::T29,d0::e0::b0::T83,d0::e0::b0::f0::t20::T3,[d0,e0,b0,f0,o2,c0,k2],[d0,e0,b0,f0,c0,g0,r24],d0::e0::y4::T29,d0::b0::l20::T29]) .nil .nil)) (.node (126,[v0::T130,x1::T132,d0::k19::T116,d0::e0::b0::m0::T25,d0::e0::b0::f0::t22::T3]) (.node (125,[l0::T143,l8::T135,[d0,e0,b0,f0,c0,x9,g0]]) .nil .nil) (.node (127,[d17::T135,h15::T135,d0::q18::T116,d0::e0::b0::f0::u0::T18]) .nil .nil))))
def R6_34 : CT := .node (112,[z0::d0::e0::f0::w21::T3,t1::T139,l10::T135,d0::e0::r6::T72,d0::e0::u11::T72,d0::e0::b0::f0::k0::T14,l0::T108]) S6_6 S6_7
def R6_35 : CT := .node (96,[a0::T136,t7::T130,d0::j2::T122,[d0,e0,n2,b0,f0,k13,g0],d0::e0::j6::T72,d0::e0::b0::T75,[d0,e0,b0,f0,l1,n1,g0],[d0,e0,b0,f0,c0,o25,g0],T136]) R6_33 R6_34
def R6_36 : CT := .node (64,[l0::T132,e5::T135,r1::d0::e0::d5::T29,o0::d0::e0::T75,d0::e0::b0::d14::T29,d0::e0::b0::y3::T29,d0::e0::b0::k16::T29,d0::e0::f0::e2::T51,o0::T110,d0::e0::c5::T29]) R6_32 R6_35
def S6_8 : CT := (.node (137,[z0::d0::e0::T68,u15::T135,d0::f1::T116,d0::e0::r0::T75,d0::e0::b0::c22::T29,[d0,e0,b0,f0,c0,g0,y2],[d0,e0,b0,f0,g0,k1,a12],e15::T116,d0::e0::r0::T32]) (.node (133,[v0::T137,n21::T135,l0::d0::e0::f0::c21::T3,v1::T132,d0::e0::l6::T72,[d0,e0,b0,f0,c0,g0,t25],[d0,e0,b0,f0,g0,i2,k1]]) (.node (131,[g19::T135,l0::d0::z17::T72,f6::T135,z1::T134,t1::u1::T116,s6::T135,o0::d0::T120,d0::d2::T118,d0::m18::T116,d0::e0::b0::u25::T25,[d0,e0,b0,f0,c0,p9,g0],[d0,e0,f0,c0,g0,y0,s7],d0::e0::y5::T29]) (.node (130,[p0::T139,l0::d0::e0::T74,d0::e0::d5::T72,d0::e0::b0::f0::o17::T3,d0::e0::b0::T100,d0::b0::l2::l20::T29]) (.node (129,[d12::T135,k4::T135,o15::T135,d0::e0::r0::T71,[d0,e0,b0,w0,f0,q9,g0],[d0,e0,b0,f0,c0,g0,h24],[d0,e0,b0,f0,p9,g0]]) .nil .nil) .nil) (.node (132,[p0::T130,i1::d0::T128,l0::d0::e0::T105,e1::T134,d0::i3::T116,d0::f1::e0::h3::T29,d0::e0::b0::u21::T29,d0::e0::b0::d21::T29,d0::e0::w0::T101,d0::e0::g3::T29]) .nil .nil)) (.node (135,[b16::T135,h13::T135,u1::T135,d0::j2::T117,d0::e0::s1::T101,d0::e0::t0::T71,[d0,e0,f0,c0,c4,g0]]) (.node (134,[o12::T135,[h2,d0,e0,b0,f0,n12,g0],i1::d0::T112,l0::d0::e0::p1::T29,z0::T138,o0::T136,d0::s17::T116,d0::e0::b0::c5::T29,d0::e0::b0::T86,d0::e0::b0::w3::T29,d0::e0::b0::f0::l1::T7,[d0,e0,b0,f0,c0,g0,i19],d0::b0::f0::c0::g1::T13,[d0,e0,b0,f0,m12,g0]]) .nil .nil) (.node (136,[h0::T129,d0::j2::b0::T97,[d0,e0,b0,f0,c0,m12,g0],m5::T109]) .nil .nil))) (.node (141,[h2::T132,i1::d15::T116,l11::T135,z9::T135,d0::e0::b0::e7::T29,d0::e0::b0::b22::T29,[d0,e0,b0,f0,c0,m10,g0],d0::e0::q0::m7::T29,d0::e0::q0::T82]) (.node (139,[[h2,d0,e0,b0,f0,c0,i2],p0::T137,o18::T135,o10::T135,i1::e15::T116,k6::T135,z1::d0::e0::j6::T29,u1::d0::e0::b0::T27,r1::T142,j16::T135,o0::d0::e0::T94,p17::T135,d0::f1::e0::b0::f0::T6,d0::d2::e0::b0::T38,d0::e0::r0::T107,d0::e0::b0::h21::T29,d0::e0::b0::f0::o21::T3,[d0,e0,b0,f0,c0,g0,d25],[d0,e0,b0,f0,m10,g0],d0::e0::i6::T29,d15::T116]) (.node (138,[m15::T135,d0::e0::r0::T93,d0::e0::b0::c14::T29,d0::e0::b0::u0::T56]) .nil .nil) (.node (140,[x1::T139,d0::e0::n2::b0::T34,d0::e0::b0::z22::T29,[d0,e0,q0,f0,c0,g0,s7],e14::T109]) .nil .nil)) (.node (143,[c19::T135,d0::e0::b0::f0::T37,d0::e0::b0::f0::l1::T10,[d0,e0,b0,f0,c0,g0,l26],e0::b0::f0::c0::c2::T11]) (.node (142,[x1::T130,[e1,d0,e0,b0,f0,d1,g0],d0::e0::m24::T78,d0::e0::b0::d18::T29,[d0,e0,b0,f0,c0,q24,g0],[d0,e0,b0,f0,c0,g0,z23]]) .nil .nil) (.node (144,[d0::w4::T116,d0::e0::s1::T78,d0::e0::b0::f0::y22::T3,d0::e0::b0::f0::v10::T1,d0::b0::f0::c0::k2::T13]) .nil .nil))))
def S6_9 : CT := (.node (153,[l0::d0::e0::x0::T29,z0::d0::e0::T75,[z1,d0,e0,b0,f0,g11,g0],o0::d0::e0::T106,d0::f1::e0::g3::T29,d0::e0::f4::T72,d0::e0::b0::k12::T29,[d0,e0,b0,g2,f0,j12,g0],d0::e0::T128,[d0,e0,f0,c0,g0,y0,k1],z0::T110,d0::e0::z2::T29,[d0,e0,b0,f0,y8,g0],[d0,e0,b0,f0,g0,i12]]) (.node (149,[d4::T135,x1::T137,z0::v1::T109,[z0,d0,e0,f0,c0,v9,g0],u1::d0::T128,d0::e0::b0::f22::T29]) (.node (147,[r4::T130,o14::T135,z25::T135,v1::T139,d0::e0::j0::b0::f0::T12,d0::e0::b0::e21::T29,d0::e0::b0::k7::T29,d0::e0::b0::T87,d0::e0::q0::g5::T29]) (.node (146,[l4::T135,d0::j2::b0::T100,d0::e0::b0::l20::T29,[d0,e0,b0,f0,o2,c0,i2],d0::e0::b0::f0::g4::T1,d0::e0::b0::f0::s20::T3]) .nil .nil) (.node (148,[v6::d0::e0::T99,e1::d0::e0::b0::q1::T0,t13::T135,o0::d0::s0::T61,d0::e0::r0::T90,d0::e0::b0::f0::w6::T3,[d0,e0,b0,f0,c0,i25,g0],[d0,e0,f0,c0,u6,g0]]) .nil .nil)) (.node (151,[x10::T135,l0::t1::T109,z1::d0::e0::b0::T33,u1::d0::T112,b1::d0::e0::b0::b22::T3,d0::e0::x0::b0::s21::T3,d0::e0::b0::f0::a1::T18,d0::e0::m1::T101,d0::e0::f0::c0::w2::T7,d0::e0::b0::T35,[d0,e0,f0,g0,y0,k1]]) (.node (150,[s6::b2::T109,d0::e0::l6::T102,d0::o19::T72,[d0,e0,b0,f0,n12,g0]]) .nil .nil) (.node (152,[d0::e0::b0::T77,d0::e0::b0::l23::T29,d0::e0::b0::f0::n12::T3,d0::e0::b0::f0::c1::T14,d0::e0::f0::h1::T51]) .nil .nil))) (.node (157,[a0::T132,h2::T130,d0::e0::b0::k22::T29,[d0,e0,b0,f0,c0,g0,a12],T132]) (.node (155,[g12::T136,h2::T139,z0::d0::e0::T107,o0::d0::e0::n2::T29,d0::p19::T116,d0::j2::T116,d0::e0::b0::c12::T29,d0::e0::b0::f0::u8::T3,d0::e0::b0::f0::y8::T3,[d0,e0,b0,f0,c0,g0,i12]]) (.node (154,[b3::T129,z0::d0::e0::T93,u1::T142,o0::T135,d0::e0::p1::b0::f0::T7,d0::e0::b0::f0::j23::T3,d0::e0::b0::w1::T56,j5::T109,l0::d0::a18::T29,T111]) .nil .nil) (.node (156,[f2::T131,[l0,d0,e0,f0,c0,t8,g0],v1::T137,d0::e0::n2::b0::T36,d0::e0::n4::T72,[d0,e0,b0,f0,c0,g0,f26]]) .nil .nil)) (.node (159,[i1::T132,t1::T143,g18::T131,d0::e0::f18::T29]) (.node (158,[[u1,d0,e0,b0,f0,m10,g0],j17::T135,d0::e0::z19::T72,d0::e0::b0::o7::T29,b14::T109]) .nil .nil) (.node (160,[o0::d0::e0::T96,d0::s0::T117,d0::e19::T116,d0::e0::h5::T69,d0::e0::b0::f0::n13::T1,d0::e0::b0::f0::l1::T8,d0::e0::m1::T78,d0::e0::T80]) .nil .nil))))
def R6_37 : CT := .node (145,[z0::T134,m17::T135,b2::e0::b0::T99,d0::e0::b0::g2::T25,d0::e0::f0::t9::T51]) S6_8 S6_9
def S6_10 : CT := (.node (169,[n6::T135,p0::T129,p10::T135,d0::l14::T116,[d0,e0,b0,f0,c0,g0,h25],e0::x0::b0::p14::T29,d0::e0::x7::T29]) (.node (165,[d0::e0::b0::i23::T29,d0::e0::b0::f0::T58,d0::e0::z6::T29]) (.node (163,[v0::T129,h17::T135,f6::d0::e0::T85,o14::e0::b0::T82,x16::T135,z1::d0::e20::T72,d0::e0::b0::g6::T29,d0::T143,d0::e0::e6::T29,d0::d20::T72,e0::b0::n14::T29]) (.node (162,[s15::T135,o0::d0::e0::T92,d0::e0::u16::T72,d0::e0::j0::T71,d0::e0::q0::T107,d0::e0::f0::o2::T51,d0::e0::t3::T29]) .nil .nil) (.node (164,[h2::T137,u3::T135,i1::d0::e0::t3::T29,z0::d0::e0::T90,d0::e0::i5::T68,d0::e0::r0::T83,d0::e0::n4::T92,d0::e0::b0::f0::l1::T12,d0::e0::b0::f0::o4::T3,d0::e0::s3::T29,[d0,e0,f0,c0,m4,g0]]) .nil .nil)) (.node (167,[v8::T135,p16::T135,d0::w18::T116,d0::e0::n2::T73,[d0,e0,b0,f0,c0,g0,f24]]) (.node (166,[i1::d0::e0::s3::T29,d0::e0::b0::f0::b12::T1,[d0,e0,b0,f0,c0,h9,g0]]) .nil .nil) (.node (168,[f2::T136,d0::e0::b0::f0::e2::T1,[d0,e0,b0,f0,q9,g0]]) .nil .nil))) (.node (173,[a0::T130,i1::T139,p2::T129,b2::T131,d0::o19::T116,d0::e0::e11::T72,d0::e0::b0::w8::T29,[d0,e0,b0,y1,f0,d11,g0],t2::T109,T130,[d0,e0,b0,f0,g0,c11]]) (.node (171,[a0::T139,l0::T138,z0::d0::t14::T61,o0::d0::e0::T102,d0::t12::T116,[d0,j2,e0,b0,f0,c0,k2],d0::e0::d6::T72,d0::e0::r0::T100,d0::e0::b0::p14::T29,d0::e0::b0::T94,d0::e0::q0::T90,T139]) (.node (170,[v15::T135,d0::e0::b0::f0::q9::T3]) .nil .nil) (.node (172,[b5::T135,b1::T131,d0::e0::b0::f0::k0::T18]) .nil .nil)) (.node (175,[g12::T135,i1::T130,r1::T139,[d0,e0,b0,f0,c0,g0,c11],[d0,e0,b0,f0,c0,g0,u2],d0::e0::f0::c0::g1::T10]) (.node (174,[l0::d0::e0::T68,m5::T131,d0::e0::p7::T72,d0::e0::b0::f0::n1::T18,u14::T109]) .nil .nil) (.node (176,[u1::d0::s0::T72,u1::T132,d0::e0::b0::l19::T29,d0::e0::b0::f0::q3::T3,[d0,e0,b0,f0,c0,g0,x24],u1::d0::T78,d0::e0::z3::T32]) .nil .nil))))
def S6_11 : CT := (.node (185,[b2::T136,k15::T134,d0::w17::T116,d0::e0::b0::x21::T29,d0::e0::b0::f0::q17::T3,d0::e0::b0::T106,d0::e0::b0::f0::c4::T18,d0::e0::f0::c0::k2::T10,e0::n0::T123,b8::T109]) (.node (181,[d0::e0::n0::T71,d0::e0::h3::T72,d0::e0::b0::w20::T29,d0::e0::b0::l1::T57]) (.node (179,[x1::T129,h10::T135,d0::e0::b0::m1::T40,d0::e0::b0::T41]) (.node (178,[r5::T135,d0::f1::T113,d0::o8::T116,d0::d2::T124,d0::e0::h7::T72,d0::e0::z3::T107,d0::e0::b0::f0::o23::T3,d0::e0::b0::f0::q25::T3,d0::e0::b0::f0::j11::T11,d0::e0::y5::T88,d0::e0::l2::T101]) .nil .nil) (.node (180,[a0::T137,i7::T135,f2::d0::e0::h7::T29,z0::d0::e0::T83,d0::s0::T116,[d0,e0,n2,b0,f0,o2,c0],d0::e0::r0::f0::o21::T3,[d0,e0,b0,f0,c0,g26,g0],d0::e0::b0::r22::T3,[d0,e0,b0,f0,d13,g0],d0::e0::g7::T29,T137]) .nil .nil)) (.node (183,[f5::T135,[b1,d0,e0,b0,f0,h1,g0],z14::T135,d0::e16::T116,d0::e0::b0::f0::o24::T3,[d0,e0,b0,f0,g0,a2,k1]]) (.node (182,[l16::T135,i1::T137,l0::T134,l8::T130,o0::d0::e0::T81,d0::e0::b0::f0::d13::T3,[d0,e0,b0,f0,c0,a25,g0],[d0,e0,b0,f0,g0,i0,o1],e0::s1::T125,d17::T116,d0::e0::b0::h23::T3]) .nil .nil) (.node (184,[r1::T137,b1::T136,d0::e0::p1::b0::f0::T12,[d0,e0,b0,f0,g0,k1,g13],d0::e0::q0::T97,o15::T116,[d0,e0,b0,f0,h11,g0]]) .nil .nil))) (.node (189,[d17::e0::b0::T83,d0::a20::T116,d0::e0::b0::e17::T29,[d0,e0,b0,f0,l1,j19,g0],[d0,e0,b0,f0,l1,d1,g0],[d0,e0,b0,f0,c0,g0,c13],e0::b0::T86]) (.node (187,[z0::d0::e0::T100,d0::e0::n2::T72,d0::e0::b0::e13::T29,[d0,e0,b0,l2,f0,d13,g0],d0::e0::b0::f0::j15::T3,d0::e0::q0::T83,d0::e0::u21::T101,[d0,e0,b0,f0,g0,c13]]) (.node (186,[p0::d0::T124,h0::d0::e0::b0::f0::T12,l0::v1::T109,l0::e0::T123,s6::T139,o0::d0::e0::T85,d0::e0::s25::T73,d0::e0::d20::T72,[d0,e0,x0,b0,f0,c0,y0],d0::e0::t0::b0::T34,d0::e0::b0::y6::T29,d0::e0::b0::j22::T29,d0::e0::b0::f0::o6::T3,d0::e0::b0::f0::h11::T3]) .nil .nil) (.node (188,[f2::T135,d0::i18::T116,d0::e0::r0::T87,d0::e0::b0::k18::T29,[d0,e0,b0,f0,c0,g0,b24]]) .nil .nil)) (.node (191,[l0::d0::e0::T93,g18::T135,d0::s1::T124]) (.node (190,[h0::T138,p6::T135,l0::d0::e0::T75,u1::T139,[d0,e0,b0,f0,c0,g25,g0],l0::T110]) .nil .nil) (.node (192,[l0::d0::e0::T107,z0::u1::T109,o0::d0::e0::T76,d0::f1::T121,d0::u18::T116,d0::e0::b0::T96,[d0,e0,b0,f0,c0,k26,g0]]) .nil .nil))))
def R6_38 : CT := .node (177,[l0::d0::a18::T61,z0::r1::T109,z0::d0::e0::T97,d0::e0::f14::T72,d0::e0::n8::T72,[d0,e0,b0,f0,c0,e12,g0],d0::e0::T64]) S6_10 S6_11
def R6_39 : CT := .node (161,[l0::d0::d2::T61,r1::T132,d0::e0::r0::T97,d0::e0::b0::b11::T29,[d0,e0,b0,f0,c0,g0,j26],d0::e0::q0::T93]) R6_37 R6_38
def S6_12 : CT := (.node (201,[h0::T134,l0::d0::e0::T90,t1::b2::T116,i20::T135,o0::T133,d0::f1::T118,d0::e0::b0::q6::T29,d0::e0::b0::y5::T29,d0::e0::b0::f0::y23::T3,[d0,e0,b0,f0,c0,k2,m2],[d0,e0,b0,f0,c0,g0,s23],e0::b0::f0::d1::T48]) (.node (197,[n21::T137,z1::T131,o0::d0::e0::f18::T29,d0::e0::b0::f0::l1::T14,d0::e0::b0::f0::x20::T3,d0::e0::b0::f0::g9::T3]) (.node (195,[o0::T132,d0::e0::b0::q1::T25,d0::e0::b0::f0::q23::T3]) (.node (194,[h2::T129,z0::d0::f1::T61,v1::T143,j14::T135,d0::s0::T128,d0::d2::b0::T89,[d0,j2,e0,b0,f0,c0,i2],d0::e0::r0::T104,d0::e0::t0::T87,d0::e0::b0::j1::T32,[d0,e0,b0,l2,f0,c0,m2],[d0,e0,b0,l2,f0,g0,c13],d0::e0::b0::r21::T29,d0::e0::b0::T92,d0::e0::q0::T100,d0::q0::T104]) .nil .nil) (.node (196,[d0::m19::T116,d0::s0::T112,d0::j2::T113,[d0,e0,b0,f0,c0,e26,g0],e0::b0::l2::T86,d0::j2::T78,d0::e0::z3::T29]) .nil .nil)) (.node (199,[b8::d0::e0::T100,e1::e0::T126,t1::T144,u1::T137,d0::w4::T121,d0::e0::p1::T71,d0::e0::b0::i4::T29,d0::e0::b0::f0::c8::T3,d0::e0::b0::f0::x17::T3,[d0,e0,b0,f0,c0,s4,g0],[d0,e0,f0,c0,g0,a8]]) (.node (198,[e1::T131,d0::e0::b0::y1::T32]) .nil .nil) (.node (200,[t1::b1::T116,o0::d0::e0::T98,d0::e0::d10::T72,[d0,e0,t0,b0,f0,g0,j9],d0::e0::i5::T29]) .nil .nil))) (.node (205,[b2::T135,[d0,e0,b0,f0,c0,c4,g0]]) (.node (203,[d0::T144,d0::e0::f0::o6::T52,z4::T109]) (.node (202,[q13::T136,f2::d0::T128,d0::e0::x18::T72,d0::e0::b0::i13::T29,d0::e0::b0::g3::T29,d0::e0::b0::f0::k21::T3,[d0,e0,b0,f0,c0,g0,q26],d0::e0::c14::T78,d0::e0::f0::u0::T51,o14::T116]) .nil .nil) (.node (204,[o20::T135,f2::d0::T112,z0::d0::e0::T87,b1::T135,d0::e0::r0::T88,d0::e0::b0::m0::T32,[d0,e0,b0,f0,c0,g0,g13]]) .nil .nil)) (.node (207,[b23::T135,d0::e0::r0::T73,d0::e0::b0::f0::i22::T3,d0::e0::b0::f0::d1::T14,d0::e0::b0::f0::n15::T3]) (.node (206,[h6::T135,m5::T135,b1::d0::e0::b0::f0::T6,d0::e0::s25::T72,d0::e0::b0::h12::T29,[d0,e0,b0,f0,c0,g0,p24]]) .nil .nil) (.node (208,[p8::T135,c6::T131,d0::y7::T116,d0::j2::e0::x7::T29,d0::e0::x0::b0::t21::T3,[d0,e0,f0,c0,g0,y0,i2],d0::e0::b0::s21::T3,d0::e0::w7::T29]) .nil .nil))))
def S6_13 : CT := (.node (217,[v0::T138,l0::d0::e0::T83,w16::T135,d0::e0::q0::T104]) (.node (213,[d0::e0::t0::T73,d0::e0::b0::q1::f0::T14,d0::e0::b0::f0::c23::T3,d0::e0::b0::f0::u22::T3,d0::e0::b0::f0::l13::T3,[d0,e0,f0,c0,k2,g0,a8],d0::e0::p5::T29]) (.node (211,[z0::T131,o0::d0::e0::T84,d0::e0::n2::b0::y1::T3,d0::e0::b0::f0::c7::T3,d0::e0::b0::f0::d22::T3,d0::e0::q0::T87,[d0,e0,b0,f0,l13,g0]]) (.node (210,[a0::T129,z0::d0::e0::T104,e1::T136,e14::T135,d0::j2::T121,T129]) .nil .nil) (.node (212,[i1::T129,z0::d0::j2::T61,d0::e0::r0::T94,d0::e0::p4::T72,d0::e0::b0::f0::j25::T3,d0::e0::b0::f0::c1::T18]) .nil .nil)) (.node (215,[d0::e0::p1::b0::q1::T0,d0::T141,d0::e0::b0::t24::T29,d0::e0::b0::f0::y24::T3,[d0,e0,b0,f0,c0,g0,d26]]) (.node (214,[l0::r1::T109,l0::d0::e0::T97,d0::e0::b0::u4::T29,d0::e0::b0::T81]) .nil .nil) (.node (216,[t1::T134,m14::T135,[d0,e0,b0,f0,l1,e4,g0]]) .nil .nil))) (.node (221,[d0::z13::T116,d0::s0::T113,d0::k20::T116,[d0,e0,p1,b0,f0,c0,o1],[d0,e0,b0,f0,g0,y0,k1],d2::T141]) (.node (219,[j4::T135,d0::j2::T118,[d0,e0,p1,b0,q1,f0,c0],d0::e0::b0::f0::p11::T3]) (.node (218,[z5::T135,o0::T137,o0::d0::e0::f0::a9::T3,d0::e0::x0::T71,d0::e0::b0::T85,[d0,e0,b0,f0,c0,u6,g0],d0::e0::f0::w1::T51]) .nil .nil) (.node (220,[z0::d0::T120]) .nil .nil)) (.node (223,[z0::T136,b1::T142,d0::e0::r2::T72,d0::e0::z2::T72,d0::e0::b0::g2::T32,[d0,e0,b0,f0,k9,g0]]) (.node (222,[q13::T135,[d0,e0,n0,b0,f0,g0,x8],d0::e0::b0::f0::w9::T3,[d0,e0,b0,f0,c0,v18,g0],e0::s1::T127]) .nil .nil) (.node (224,[x5::T135,j5::T135,l0::d0::a18::T72,l0::d0::e0::T100,b2::T142,d0::e0::d8::T72,d0::e0::r0::f0::o24::T3,d0::e0::T123,[d0,e0,b0,f0,c0,o13,g0],[d0,e0,b0,f0,c0,i2,m2],d0::e0::b0::m11::T0,[d0,e0,f0,c0,g0,n24],d0::z17::T72]) .nil .nil))))
def R6_40 : CT := .node (209,[v0::d0::e0::b0::w0::T3,p6::b2::T109,z1::T136,[e1,d0,e0,b0,f0,h1,g0],s2::T131,o0::T139,[d0,e0,p1,b0,f0,d1,g0],d0::e0::b0::i6::T29,d0::e0::b0::y1::T56]) S6_12 S6_13
def S6_14 : CT := (.node (233,[d0::o8::T121,d0::e0::r0::T96,d0::e0::t0::T72,d0::e0::b0::m21::T29,d0::e0::b0::p13::T29,d0::e0::b0::e6::T29,[d0,e0,b0,f0,c0,k8,g0],r14::T109]) (.node (229,[x1::b2::T116,f2::T132,l0::u1::T109,z1::T135,d0::e0::t11::T72,d0::e0::f18::T72,[d0,e0,x0,b0,f0,g0,r9],d0::e0::b0::f19::T29,d0::e0::b0::u25::T29,d0::e0::b0::f0::T35]) (.node (227,[x1::T144,d0::e0::r0::T72,d0::e0::b0::z11::T29,d0::e0::b0::z20::T29,d0::e0::b0::f0::u20::T3,d0::e0::q0::T88]) (.node (226,[n6::T130,l0::d0::e0::d21::T29,o0::d0::e0::T99,q14::e0::x0::T72,d0::d2::e0::b0::m1::T3,d0::d2::T115,d0::e0::t6::T72,d0::e0::r0::T106,d0::e0::b0::m11::T29,d0::e0::f0::a1::T51,t7::T109,d0::d2::T59,e0::b0::p14::T29]) .nil .nil) (.node (228,[v0::T134,z0::d0::e0::T94,b14::T135,o0::d0::e0::j0::T29,q14::T135,d0::d2::e0::b0::T57,d0::o19::b0::T92,d0::e0::n2::T69,d0::e0::b0::f0::x12::T3,[d0,e0,b0,f0,c0,g0,k11],d0::b0::f0::n19::T3]) .nil .nil)) (.node (231,[l0::d0::f1::T61]) (.node (230,[e1::T135,o0::d0::e0::T103,d0::e0::c25::T72,d0::e0::b0::T80,[d0,e0,b0,f0,c0,g0,u13]]) .nil .nil) (.node (232,[e1::d0::e0::b0::f0::T6,q5::T135,u1::d0::e0::p5::T29,d0::e0::t3::T72,d0::e0::b0::f0::a19::T3,d0::e0::b0::T98,[d0,e0,b0,f0,c0,g0,v24],[d0,e0,b0,f0,c0,g0,g17],d0::e0::o5::T29]) .nil .nil))) (.node (237,[f2::d0::e0::b0::g2::T3,z0::d0::s0::T61]) (.node (235,[d0::s0::T121,d0::e0::r0::T92,d0::e0::z6::T72,d0::e0::q0::T94]) (.node (234,[j8::T135,p0::T134,o0::d0::e0::T89,d0::e0::i26::T72,d0::e0::b0::s3::T29,d0::e0::b0::g2::T56,[d0,e0,b0,f0,c0,m4,g0],[d0,e0,b0,f0,c0,g0,r26],x1::l0::T61]) .nil .nil) (.node (236,[r20::T135,d0::T140,d0::e18::T116,d0::e0::n2::b0::g2::T3,d0::e0::b0::w0::T25,d0::e0::b0::f0::b15::T3]) .nil .nil)) (.node (239,[b1::d0::e0::b0::T35,d0::e0::s1::T71,d0::e0::x7::T72,d0::e0::t0::T96]) (.node (238,[g16::T135,d0::e0::r0::f0::g9::T3,d0::e0::b0::f0::c2::T18,[d0,e0,f0,d1,c0,g0,y2]]) .nil .nil) (.node (240,[c6::T135,d0::e0::j0::T73,d0::e0::b0::f0::m3::T3,[d0,e0,b0,f0,c0,g0,l25],d0::e0::q0::f0::q3::T3,[d0,e0,f0,c0,g0,y0,m2],[d0,e0,f0,c0,g0,s18]]) .nil .nil))))
def S6_15 : CT := (.node (249,[l0::d0::j2::T61,l0::d0::e0::f0::u8::T3,z0::d0::u18::T61,z0::d0::e0::T96,d0::e0::b0::t10::T29,d0::e0::b0::f0::p12::T3,d0::e0::q0::T106,d0::e0::f0::n1::T51,d0::e0::t18::T29]) (.node (245,[f2::T130,b1::T132,o0::d0::e0::T91,d0::e0::b0::f0::r25::T18,[d0,e0,b0,h1,c0,g0,m22]]) (.node (243,[f2::T139,t2::T135,z0::T135,d0::e0::b0::T84,d0::e0::b0::l21::T29,o0::T108]) (.node (242,[x1::e0::b0::T85,r12::T135,z0::d0::e0::x21::T29,z0::d0::e0::T106,c20::T135,d0::e0::n2::T101,d0::e0::d3::T72,d0::e0::b0::f0::v10::T3,[d0,e0,b0,f0,g0,i0,k1],[d0,e0,f0,n1,c0,m4,g0]]) .nil .nil) (.node (244,[x1::T134,z0::d0::e0::n2::T29,u14::T135,d0::s0::T118,d0::e0::r0::T102,d0::e0::b0::f0::g4::T3]) .nil .nil)) (.node (247,[p6::T130,l0::d0::e0::T104,o0::d0::e0::n0::T29,d0::j2::e0::w7::T29,d0::e0::z17::T72,d0::e0::b0::l9::T29,d0::e0::f0::k0::T51,d0::x0::b0::p18::T29]) (.node (246,[u1::d0::T124,b2::T132,d0::e0::a23::T72,d0::e0::z3::T73,d0::e0::b0::b21::T29,d0::e0::b0::f0::e2::T18,[d0,e0,b0,f0,c0,o3,g0]]) .nil .nil) (.node (248,[l0::T131,o0::d0::e0::j21::T29,d0::e0::b0::m8::T29]) .nil .nil))) (.node (253,[j3::T135,g10::T135,d0::e0::b0::f0::o22::T3,[d0,e0,b0,f0,c0,i10,g0]]) (.node (251,[z0::d0::e0::T92,k10::T135,u1::d0::e0::o5::T29,e14::T132,v1::T134,d0::e0::n2::T78,d0::e0::b0::p22::T29,d0::e0::b0::f0::n19::T3]) (.node (250,[d0::e0::b0::g7::T29,d0::e0::T124,d0::e0::b0::f0::a9::T3,[d0,e0,b0,f0,c0,g0,p20]]) .nil .nil) (.node (252,[f2::d0::e0::g7::T29,f2::T137,z1::d0::e0::i6::T29,n16::T135]) .nil .nil)) (.node (255,[b8::T135,t1::d0::T122,u5::T131,o0::d0::e0::T95,c15::T135,d0::e0::r0::T81,d0::e0::b0::m1::T25,[d0,e0,b0,f0,c0,e10,g0],[d0,e0,b0,f0,g0,k1,a4]]) (.node (254,[e3::T131]) .nil .nil) (.node (256,[[o0,d0,e0,f0,c0,z8,g0],i14::T135,[d0,e0,b0,f0,l1,h1,g0],[d0,e0,b0,f0,c0,g0,q19],[d0,e0,b0,f0,c0,g0,m6],d0::e0::q0::T96]) .nil .nil))))
def R6_41 : CT := .node (241,[l0::d0::e0::T87,s2::T135,d0::e0::b7::T72,d0::e0::b0::f0::k23::T3,d0::e0::b0::T101]) S6_14 S6_15
def R6_42 : CT := .node (225,[d0::e0::b0::e25::T29,d0::e0::b0::f0::v21::T3,d0::e0::b0::f0::k9::T3]) R6_40 R6_41
def R6_43 : CT := .node (193,[f21::T135,y13::T135,d0::e0::b0::y4::T29]) R6_39 R6_42
def R6_44 : CT := .node (128,[n7::T135,p15::T135,d0::e0::b0::f0::g22::T3]) R6_36 R6_43
def S7_0 : CT := (.node (23,[l0::T135]) (.node (9,[d0::e0::b0::T89]) (.node (3,[d0::e0::j0::T72]) (.node (1,[d0::e0::b0::T99]) .nil .nil) (.node (5,[d0::e0::b0::T103]) .nil .nil)) (.node (20,[d0::e0::b0::T91]) (.node (18,[T134]) .nil .nil) (.node (22,[d0::e0::n0::T72]) .nil .nil))) (.node (40,[d0::e0::p1::T72]) (.node (36,[d0::e0::b0::T74]) (.node (30,[d0::e0::T126]) .nil .nil) (.node (38,[d0::e0::b0::T105]) .nil .nil)) (.node (57,[t1::T135]) (.node (42,[h0::T135]) .nil .nil) (.node (59,[d0::e0::x0::T72]) .nil .nil))))
def S7_1 : CT := (.node (96,[d0::e0::b0::T75,T136]) (.node (80,[d0::T142]) (.node (75,[p0::T135]) (.node (69,[v0::T135]) .nil .nil) (.node (77,[d0::e0::b0::T82]) .nil .nil)) (.node (85,[x1::T135]) (.node (84,[T131]) .nil .nil) (.node (92,[v1::T135]) .nil .nil))) (.node (107,[d0::e0::b0::T90]) (.node (98,[d0::e0::b0::T107]) (.node (97,[d0::e0::b0::T93]) .nil .nil) (.node (100,[h2::T135]) .nil .nil)) (.node (120,[r1::T135,d0::e0::b0::T97]) (.node (118,[i1::T135]) .nil .nil) (.node (123,[d0::e0::b0::T83]) .nil .nil))))
def R7_45 : CT := .node (67,[d0::d2::T116]) S7_0 S7_1
def S7_2 : CT := (.node (163,[d0::T143]) (.node (153,[d0::e0::T128]) (.node (137,[d0::f1::T116]) (.node (135,[u1::T135]) .nil .nil) (.node (147,[d0::e0::b0::T87]) .nil .nil)) (.node (155,[d0::j2::T116]) (.node (154,[o0::T135]) .nil .nil) (.node (157,[T132]) .nil .nil))) (.node (185,[d0::e0::b0::T106]) (.node (173,[T130]) (.node (171,[d0::e0::b0::T94,T139]) .nil .nil) (.node (180,[d0::s0::T116,T137]) .nil .nil)) (.node (188,[f2::T135]) (.node (187,[d0::e0::n2::T72]) .nil .nil) (.node (192,[d0::e0::b0::T96]) .nil .nil))))
def S7_3 : CT := (.node (227,[d0::e0::r0::T72]) (.node (210,[T129]) (.node (204,[b1::T135]) (.node (203,[d0::T144]) .nil .nil) (.node (205,[b2::T135]) .nil .nil)) (.node (218,[d0::e0::b0::T85]) (.node (214,[d0::e0::b0::T81]) .nil .nil) (.node (224,[d0::e0::T123]) .nil .nil))) (.node (233,[d0::e0::t0::T72]) (.node (230,[e1::T135]) (.node (229,[z1::T135]) .nil .nil) (.node (232,[d0::e0::b0::T98]) .nil .nil)) (.node (243,[z0::T135,d0::e0::b0::T84]) (.node (241,[d0::e0::b0::T101]) .nil .nil) (.node (250,[d0::e0::T124]) .nil .nil))))
def R7_46 : CT := .node (194,[d0::e0::b0::T92]) S7_2 S7_3
def R7_47 : CT := .node (130,[d0::e0::b0::T100]) R7_45 R7_46
def layer4 : CT := R4_14
def layer5 : CT := R5_29
def layer6 : CT := R6_44
def layer7 : CT := R7_47
def layers (k : Nat) : CT := if k=4 then layer4 else if k=5 then layer5 else if k=6 then layer6 else if k=7 then layer7 else .nil
def table (k : Nat) (b : Fin 257) : List (List W) := PEqualNP.Outside.V_meta_112302__k12_aux.Tree.lookup b.val (layers k)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_0 : checkRows (validNode table 4) S4_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_1 : checkRows (validNode table 4) S4_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_2 : checkRows (validNode table 4) S4_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_3 : checkRows (validNode table 4) S4_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_4 : checkRows (validNode table 4) S4_4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_5 : checkRows (validNode table 4) S4_5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_6 : checkRows (validNode table 4) S4_6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_7 : checkRows (validNode table 4) S4_7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_8 : checkRows (validNode table 4) S4_8 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_9 : checkRows (validNode table 4) S4_9 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_10 : checkRows (validNode table 4) S4_10 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_11 : checkRows (validNode table 4) S4_11 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_12 : checkRows (validNode table 4) S4_12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_13 : checkRows (validNode table 4) S4_13 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_14 : checkRows (validNode table 4) S4_14 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_15 : checkRows (validNode table 4) S4_15 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_0 : checkRows (validNode table 5) S5_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_1 : checkRows (validNode table 5) S5_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_2 : checkRows (validNode table 5) S5_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_3 : checkRows (validNode table 5) S5_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_4 : checkRows (validNode table 5) S5_4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_5 : checkRows (validNode table 5) S5_5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_6 : checkRows (validNode table 5) S5_6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_7 : checkRows (validNode table 5) S5_7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_8 : checkRows (validNode table 5) S5_8 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_9 : checkRows (validNode table 5) S5_9 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_10 : checkRows (validNode table 5) S5_10 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_11 : checkRows (validNode table 5) S5_11 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_12 : checkRows (validNode table 5) S5_12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_13 : checkRows (validNode table 5) S5_13 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_14 : checkRows (validNode table 5) S5_14 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_15 : checkRows (validNode table 5) S5_15 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_0 : checkRows (validNode table 6) S6_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_1 : checkRows (validNode table 6) S6_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_2 : checkRows (validNode table 6) S6_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_3 : checkRows (validNode table 6) S6_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_4 : checkRows (validNode table 6) S6_4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_5 : checkRows (validNode table 6) S6_5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_6 : checkRows (validNode table 6) S6_6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_7 : checkRows (validNode table 6) S6_7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_8 : checkRows (validNode table 6) S6_8 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_9 : checkRows (validNode table 6) S6_9 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_10 : checkRows (validNode table 6) S6_10 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_11 : checkRows (validNode table 6) S6_11 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_12 : checkRows (validNode table 6) S6_12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_13 : checkRows (validNode table 6) S6_13 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_14 : checkRows (validNode table 6) S6_14 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_15 : checkRows (validNode table 6) S6_15 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS7_0 : checkRows (validNode table 7) S7_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS7_1 : checkRows (validNode table 7) S7_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS7_2 : checkRows (validNode table 7) S7_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS7_3 : checkRows (validNode table 7) S7_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid4 : checkRows (validNode table 4) layer4 = true := by
  exact (checkRows_node (validNode table 4) 129 [d0::z17::T28] R4_6 R4_13 (checkRows_node (validNode table 4) 64 [q14::T64,d0::j32::T29,d0::z17::n22::T3,[d0,z17,f0,j12,g0]] R4_2 R4_5 (checkRows_node (validNode table 4) 31 [z0::d0::e0::T16,[d0,z17,c0,g0,w30]] R4_0 R4_1 (checkRows_node (validNode table 4) 15 [d0::e0::r0::T16,d0::x29::T25,d0::b0::z29::T20] S4_0 S4_1 cS4_0 (by decide +kernel) cS4_1) (by decide +kernel) (checkRows_node (validNode table 4) 48 [d0::e0::b27::T18] S4_2 S4_3 cS4_2 (by decide +kernel) cS4_3)) (by decide +kernel) (checkRows_node (validNode table 4) 93 [[d0,e0,g0,y0,q30],d0::x29::T32] R4_3 R4_4 (checkRows_node (validNode table 4) 78 [[d0,z17,f0,g11,g0],d0::q31::T29,l32::T86] S4_4 S4_5 cS4_4 (by decide +kernel) cS4_5) (by decide +kernel) (checkRows_node (validNode table 4) 110 [e29::e0::n30::T3] S4_6 S4_7 cS4_6 (by decide +kernel) cS4_7))) (by decide +kernel) (checkRows_node (validNode table 4) 195 [[z17,f0,c0,g0,s16]] R4_9 R4_12 (checkRows_node (validNode table 4) 161 [d0::f0::e30::T3] R4_7 R4_8 (checkRows_node (validNode table 4) 147 [x1::z17::T36] S4_8 S4_9 cS4_8 (by decide +kernel) cS4_9) (by decide +kernel) (checkRows_node (validNode table 4) 179 [d0::u31::T29] S4_10 S4_11 cS4_10 (by decide +kernel) cS4_11)) (by decide +kernel) (checkRows_node (validNode table 4) 227 [t1::e0::b0::T16,[e0,w15,g0,y0,k1],z17::T86] R4_10 R4_11 (checkRows_node (validNode table 4) 214 [l0::T63,o15::c30::T29,d0::e0::a27::T18] S4_12 S4_13 cS4_12 (by decide +kernel) cS4_13) (by decide +kernel) (checkRows_node (validNode table 4) 244 [d0::z17::m30::T3] S4_14 S4_15 cS4_14 (by decide +kernel) cS4_15))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid5 : checkRows (validNode table 5) layer5 = true := by
  exact (checkRows_node (validNode table 5) 120 [p6::T109,d0::e0::b0::T27,d0::e0::b0::y1::T18] R5_21 R5_28 (checkRows_node (validNode table 5) 64 [o0::T110] R5_17 R5_20 (checkRows_node (validNode table 5) 35 [l0::e0::f0::T37] R5_15 R5_16 (checkRows_node (validNode table 5) 16 [l0::d0::e0::T41] S5_0 S5_1 cS5_0 (by decide +kernel) cS5_1) (by decide +kernel) (checkRows_node (validNode table 5) 51 [d0::d2::q0::T31] S5_2 S5_3 cS5_2 (by decide +kernel) cS5_3)) (by decide +kernel) (checkRows_node (validNode table 5) 89 [d0::e0::n2::T22] R5_18 R5_19 (checkRows_node (validNode table 5) 77 [m5::d0::T68,d0::z17::f0::c21::T3] S5_4 S5_5 cS5_4 (by decide +kernel) cS5_5) (by decide +kernel) (checkRows_node (validNode table 5) 105 [d0::d2::T64] S5_6 S5_7 cS5_6 (by decide +kernel) cS5_7))) (by decide +kernel) (checkRows_node (validNode table 5) 180 [T137,d0::e0::b0::r22::T3,[d0,e0,b0,f0,d13,g0]] R5_24 R5_27 (checkRows_node (validNode table 5) 158 [b14::T109] R5_22 R5_23 (checkRows_node (validNode table 5) 140 [e14::T109] S5_8 S5_9 cS5_8 (by decide +kernel) cS5_9) (by decide +kernel) (checkRows_node (validNode table 5) 171 [T139] S5_10 S5_11 cS5_10 (by decide +kernel) cS5_11)) (by decide +kernel) (checkRows_node (validNode table 5) 214 [l0::T63,l0::d0::e0::y1::T18,l0::d0::e0::T27] R5_25 R5_26 (checkRows_node (validNode table 5) 196 [d0::j2::T78,d0::e0::z3::T29] S5_12 S5_13 cS5_12 (by decide +kernel) cS5_13) (by decide +kernel) (checkRows_node (validNode table 5) 233 [r14::T109,d0::e0::b0::p23::T18] S5_14 S5_15 cS5_14 (by decide +kernel) cS5_15))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid6 : checkRows (validNode table 6) layer6 = true := by
  exact (checkRows_node (validNode table 6) 128 [n7::T135,p15::T135,d0::e0::b0::f0::g22::T3] R6_36 R6_43 (checkRows_node (validNode table 6) 64 [l0::T132,e5::T135,r1::d0::e0::d5::T29,o0::d0::e0::T75,d0::e0::b0::d14::T29,d0::e0::b0::y3::T29,d0::e0::b0::k16::T29,d0::e0::f0::e2::T51,o0::T110,d0::e0::c5::T29] R6_32 R6_35 (checkRows_node (validNode table 6) 32 [t2::d0::e0::T98,z0::d0::e0::T98,e5::T131,d0::e0::b0::v22::T29,d0::e0::b0::f0::l1::T9,[d0,e0,b0,f0,c0,g0,u10]] R6_30 R6_31 (checkRows_node (validNode table 6) 16 [b4::T136,z4::T135,d0::e0::r0::T98,d0::e0::b0::q1::T32,d0::e0::b0::m9::T29,[d0,e0,b0,f0,c0,g0,n20],d0::e0::y1::T101] S6_0 S6_1 cS6_0 (by decide +kernel) cS6_1) (by decide +kernel) (checkRows_node (validNode table 6) 48 [f11::T135,o0::d0::e0::T68,d0::e0::u24::T72,d0::e0::b0::h18::T29,[d0,e0,b0,f0,c0,y25,g0],d0::e0::q0::T101,e0::b0::f0::w1::T52] S6_2 S6_3 cS6_2 (by decide +kernel) cS6_3)) (by decide +kernel) (checkRows_node (validNode table 6) 96 [a0::T136,t7::T130,d0::j2::T122,[d0,e0,n2,b0,f0,k13,g0],d0::e0::j6::T72,d0::e0::b0::T75,[d0,e0,b0,f0,l1,n1,g0],[d0,e0,b0,f0,c0,o25,g0],T136] R6_33 R6_34 (checkRows_node (validNode table 6) 80 [h2::T136,t7::T132,l0::T130,l0::d0::e0::T84,d0::h19::T116,d0::T142] S6_4 S6_5 cS6_4 (by decide +kernel) cS6_5) (by decide +kernel) (checkRows_node (validNode table 6) 112 [z0::d0::e0::f0::w21::T3,t1::T139,l10::T135,d0::e0::r6::T72,d0::e0::u11::T72,d0::e0::b0::f0::k0::T14,l0::T108] S6_6 S6_7 cS6_6 (by decide +kernel) cS6_7))) (by decide +kernel) (checkRows_node (validNode table 6) 193 [f21::T135,y13::T135,d0::e0::b0::y4::T29] R6_39 R6_42 (checkRows_node (validNode table 6) 161 [l0::d0::d2::T61,r1::T132,d0::e0::r0::T97,d0::e0::b0::b11::T29,[d0,e0,b0,f0,c0,g0,j26],d0::e0::q0::T93] R6_37 R6_38 (checkRows_node (validNode table 6) 145 [z0::T134,m17::T135,b2::e0::b0::T99,d0::e0::b0::g2::T25,d0::e0::f0::t9::T51] S6_8 S6_9 cS6_8 (by decide +kernel) cS6_9) (by decide +kernel) (checkRows_node (validNode table 6) 177 [l0::d0::a18::T61,z0::r1::T109,z0::d0::e0::T97,d0::e0::f14::T72,d0::e0::n8::T72,[d0,e0,b0,f0,c0,e12,g0],d0::e0::T64] S6_10 S6_11 cS6_10 (by decide +kernel) cS6_11)) (by decide +kernel) (checkRows_node (validNode table 6) 225 [d0::e0::b0::e25::T29,d0::e0::b0::f0::v21::T3,d0::e0::b0::f0::k9::T3] R6_40 R6_41 (checkRows_node (validNode table 6) 209 [v0::d0::e0::b0::w0::T3,p6::b2::T109,z1::T136,[e1,d0,e0,b0,f0,h1,g0],s2::T131,o0::T139,[d0,e0,p1,b0,f0,d1,g0],d0::e0::b0::i6::T29,d0::e0::b0::y1::T56] S6_12 S6_13 cS6_12 (by decide +kernel) cS6_13) (by decide +kernel) (checkRows_node (validNode table 6) 241 [l0::d0::e0::T87,s2::T135,d0::e0::b7::T72,d0::e0::b0::f0::k23::T3,d0::e0::b0::T101] S6_14 S6_15 cS6_14 (by decide +kernel) cS6_15))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid7 : checkRows (validNode table 7) layer7 = true := by
  exact (checkRows_node (validNode table 7) 130 [d0::e0::b0::T100] R7_45 R7_46 (checkRows_node (validNode table 7) 67 [d0::d2::T116] S7_0 S7_1 cS7_0 (by decide +kernel) cS7_1) (by decide +kernel) (checkRows_node (validNode table 7) 194 [d0::e0::b0::T92] S7_2 S7_3 cS7_2 (by decide +kernel) cS7_3))
end PEqualNP.Outside.V_meta_112302__k12_aux.FreeData

namespace PEqualNP.Outside.V_meta_112302__k12_aux.Free
open PEqualNP.Outside.V_meta_112302__k12_aux.Floor
open PEqualNP.Outside.V_meta_112302__k12_aux.FSearch
open PEqualNP.Outside.V_meta_112302__k12_aux.Tree
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_112302__k12_aux.FreeData
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem valid : PEqualNP.Outside.V_meta_112302__k12_aux.FSearch.Valid table := by
  intro k b ws mem
  have checked : checkRows (validNode table k) (layers k) = true := by
    simpa only [layers] using
      (check_layers (fun q => validNode table q) 7 layer4 layer5 layer6 layer7
        layerValid4 layerValid5 layerValid6 layerValid7 k)
  exact lookup_sound (validNode table k) b.val (layers k) checked ws mem
def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 9) && (cuts ws == -1) && PEqualNP.Outside.V_meta_112302__k12_aux.FSearch.run table 8 (9-ws.length) ws
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 8 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 8 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have yes := PEqualNP.Outside.V_meta_112302__k12_aux.FSearch.complete table valid hg 8 ws (9-ws.length) hnd (by omega) hl'
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),by
    simp [sz,cuts_full hg hl',yes]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by decide +kernel
namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18446744060818407552 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem binary_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    8 < binaryCost gs := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  obtain ⟨t, ht, run⟩ := compile_pos gs o hg adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps t a samples.toFinset) :
      build basicOps t b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete ht samples (by decide +kernel) (lift low run)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 6 f s) : 9 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := binary_lower C.gates C.output fan computes
  have le : binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  change C.gates.length ≤ s at size
  omega

namespace Right
namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18446744069408342144 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem binary_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    8 < binaryCost gs := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  obtain ⟨t, ht, run⟩ := compile_pos gs o hg adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps t a samples.toFinset) :
      build basicOps t b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete ht samples (by decide +kernel) (lift low run)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 6 f s) : 9 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := binary_lower C.gates C.output fan computes
  have le : binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  change C.gates.length ≤ s at size
  omega

end Right
end PEqualNP.Outside.V_meta_112302__k12_aux.Free

namespace PEqualNP.Outside.V_meta_112302__k12_aux.Positive

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  try tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => if ws.Nodup then (ws == [goal] || ws == [~~~goal]) else false
  | k + 1, extra, ws => if ws.Nodup then
      (ws == [goal] || ws == [~~~goal]) ||
      (pairs ws).any (fun (a,b,r) => dispatch extra (optimized k) a b r)
    else false

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, if_pos hn, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl (.inl rfl)
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl (.inl rfl)
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases eq : x = y
  · subst y; rw [BitVec.and_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x &&& y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]; exact .inl hy
  · change reachable av (BitVec.allOnes 256 ||| y)
    rw [BitVec.allOnes_or]; exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]; exact .inl oldx
  · change reachable av (x ||| BitVec.allOnes 256)
    rw [BitVec.or_allOnes]; exact .inl (.inr (.inl rfl))
  by_cases eq : x = y
  · subst y; rw [BitVec.or_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x ||| y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) (hn : g.op ≠ .not) : reachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change op ≠ .not at hn
  have kinds : op = .and ∨ op = .or := by
    rcases hop with h | h | h
    exact Or.inl h
    exact Or.inr h
    exact False.elim (hn h)
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases kinds with rfl|rfl <;> simp only [action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (hn : ∀ g ∈ gs, g.op ≠ .not)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|mem
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (fun t ht => hn t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp)) (hn g (by simp))
    change build basicOps goal (gs.length+1) av
    rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a,ha,b,hb,ne,new,op,cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩
end PEqualNP.Outside.V_meta_112302__k12_aux.Positive

namespace PEqualNP.Outside.V_meta_112302__k12_aux.PSearch
open PEqualNP.Outside.V_meta_112302__k12_aux.Positive

def dispatchFresh (extra : Nat) (next : Nat → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w ∈ (a :: b :: r) then false else
      let v := sep w ||| base
      ((v == -1) && next extra (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
        ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

theorem dispatchFresh_complete {k extra : Nat} {a b z : W} {r kept : List W}
    (next : Nat → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hnew : z ∉ (a :: b :: r))
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatchFresh extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  dsimp only
  rw [if_neg hnew]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatchFresh extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatchFresh extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps g k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      have hnew : z ∉ (a :: b :: r) := by
        intro hz
        apply hout
        exact List.mem_toFinset.mpr (perm.mem_iff.mpr hz)
      apply dispatchFresh_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) hnew (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def fingerprint (ws : List W) : Fin 1021 :=
  ⟨(ws.foldl (fun n w => n + w.toNat) 0) % 1021, Nat.mod_lt _ (by decide)⟩

def key (k : Nat) (ws : List W) : Fin 1021 :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then fingerprint ws else 0

def canonical (ws : List W) : List W :=
  List.insertionSort (fun a b => a.toNat ≤ b.toNat) ws

theorem canonical_perm (ws : List W) : (canonical ws).Perm ws :=
  List.perm_insertionSort _ ws

theorem canonical_set (ws : List W) : (canonical ws).toFinset=ws.toFinset := by
  ext x
  simpa only [List.mem_toFinset] using ((canonical_perm ws).mem_iff (a := x))

def normalized (k : Nat) (ws : List W) : List W :=
  if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 then canonical ws else ws

theorem normalized_set (k : Nat) (ws : List W) : (normalized k ws).toFinset=ws.toFinset := by
  unfold normalized
  split
  · exact canonical_set ws
  · rfl

def raw (table : Nat → Fin 1021 → List (List W)) : Nat → Nat → List W → Bool
  | 0, _, ws => ws == [goal] || ws == [~~~goal]
  | k+1, extra, ws => probe (fun e w =>
      if w.Nodup then
        let target := normalized k w
        if (table k (key k w)).any (fun v => v == target) then false else raw table k e w
      else false) extra ws

def run (table : Nat → Fin 1021 → List (List W)) (k extra : Nat) (ws : List W) : Bool :=
  if ws.Nodup then
    let target := normalized k ws
    if (table k (key k ws)).any (fun v => v == target) then false else raw table k extra ws
  else false

def validNode (table : Nat → Fin 1021 → List (List W)) (k : Nat) (ws : List W) : Bool :=
  decide ws.Nodup && decide (ws.length ≤ k+1) && (raw table k (k+1-ws.length) ws == false)

def Valid (table : Nat → Fin 1021 → List (List W)) : Prop :=
  ∀ k b ws, ws ∈ table k b → validNode table k ws = true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem complete (table : Nat → Fin 1021 → List (List W)) (valid : Valid table)
    {g : W} (hg : g = goal ∨ g = ~~~goal) (n : Nat) :
    ∀ (ws : List W) (extra : Nat), ws.Nodup → extra+ws.length=n+1 →
      live basicOps g n ws.toFinset → run table n extra ws = true := by
  induction n with
  | zero =>
    intro ws extra hn room h
    have rawYes (v : List W) (hv : v.Nodup) (he : live basicOps g 0 v.toFinset) :
        raw table 0 extra v = true := by
      rcases hg with rfl | rfl <;> simp [raw, hv, singleton_list hv he]
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid 0 _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized 0 ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g 0 v.toFinset := by rw [same]; exact h
      have yes := rawYes v val.1.1 liveV
      have yes' : raw table 0 (1-v.length) v = true := by
        simpa only [raw] using yes
      rw [val.2] at yes'
      contradiction
    · exact rawYes ws hn h
  | succ k ih =>
    intro ws extra hn room h
    have rawYes (v : List W) (e : Nat) (hv : v.Nodup) (hr : e+v.length=k+2)
        (he : live basicOps g (k+1) v.toFinset) : raw table (k+1) e v = true := by
      rw [raw]
      apply probe_complete hg v _ hv hr he
      intro w e hnd room h
      exact ih w e hnd room h
    unfold run
    rw [if_pos hn]
    dsimp only
    split
    · rename_i hit
      obtain ⟨v,mem,eq⟩ := List.any_eq_true.mp hit
      have val := valid (k+1) _ v mem
      simp only [validNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at val
      have same : v.toFinset = ws.toFinset := by
        have ev : v = normalized (k+1) ws := by simpa using eq
        rw [ev, normalized_set]
      have liveV : live basicOps g (k+1) v.toFinset := by rw [same]; exact h
      have yes := rawYes v (k+2-v.length) val.1.1 (by omega) liveV
      rw [val.2] at yes
      contradiction
    · exact rawYes ws extra hn room h

end PEqualNP.Outside.V_meta_112302__k12_aux.PSearch

namespace PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloorData
open PEqualNP.Outside.V_meta_112302__k12_aux.Positive
open PEqualNP.Outside.V_meta_112302__k12_aux.PSearch
open PEqualNP.Outside.V_meta_112302__k12_aux.Tree
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(BitVec.ofNat 256 (((1487145550 * 18446744073709551616 + 1915616678710051622) * 18446744073709551616 + 977025230) * 18446744073709551616 + 2231429425232806662)),
(BitVec.ofNat 256 (((9129483636 * 18446744073709551616 + 10683560925997411708) * 18446744073709551616 + 26310463291) * 18446744073709551616 + 13024875072601695596)),
(BitVec.ofNat 256 (((30094764692 * 18446744073709551616 + 725851914521665122) * 18446744073709551616 + 33349039828) * 18446744073709551616 + 2528241649079340578)),
(BitVec.ofNat 256 (((44283208031 * 18446744073709551616 + 4994146350122821838) * 18446744073709551616 + 66977991) * 18446744073709551616 + 14129711418013001802)),
(BitVec.ofNat 256 (((18446744055863247690 * 18446744073709551616 + 3312473061911250733) * 18446744073709551616 + 18446744039282706200) * 18446744073709551616 + 4172635716146251045)),
(BitVec.ofNat 256 (((18446744029546935457 * 18446744073709551616 + 17484408919067342227) * 18446744073709551616 + 34359738368) * 18446744073709551616 + 266384))]

def a0 : W := 0
def b0 : W := (0x0000000058a40a4e#64 ++ 0x1a95a3384c538326#64 ++ 0x000000003a3c38ce#64 ++ 0x1ef7a13d585b0306#64: BitVec 256)
def c0 : W := (0x000000022028dd74#64 ++ 0x9443a20eea51ad7c#64 ++ 0x000000062039cf3b#64 ++ 0xb4c1a6deaa43a56c#64: BitVec 256)
def d0 : W := (0x0000000701c9aa94#64 ++ 0x0a12be787499de62#64 ++ 0x00000007c3c1f6d4#64 ++ 0x23161e6277b8ce22#64: BitVec 256)
def e0 : W := (0x0000000a4f7c215f#64 ++ 0x454ec5a5336268ce#64 ++ 0x0000000003fe00c7#64 ++ 0xc416d1ac1972284a#64: BitVec 256)
def f0 : W := (0xfffffffbd847034a#64 ++ 0x2df844b31745472d#64 ++ 0xfffffff7fc000718#64 ++ 0x39e82e1386014525#64: BitVec 256)
def g0 : W := (0xfffffff5b7b3f4a1#64 ++ 0xf2a5194688ae3593#64 ++ 0x0000000800000000#64 ++ 0x0000000000041090#64: BitVec 256)
def h0 : W := (b0 &&& c0)
def i0 : W := (b0 ||| c0)
def j0 : W := (b0 &&& d0)
def k0 : W := (b0 ||| d0)
def l0 : W := (b0 &&& e0)
def m0 : W := (b0 ||| e0)
def n0 : W := (b0 &&& f0)
def o0 : W := (b0 ||| f0)
def p0 : W := (b0 &&& g0)
def q0 : W := (b0 ||| g0)
def r0 : W := (c0 &&& d0)
def s0 : W := (c0 ||| d0)
def t0 : W := (c0 &&& e0)
def u0 : W := (c0 ||| e0)
def v0 : W := (c0 &&& f0)
def w0 : W := (c0 ||| f0)
def x0 : W := (c0 &&& g0)
def y0 : W := (c0 ||| g0)
def z0 : W := (d0 &&& e0)
def a1 : W := (d0 ||| e0)
def b1 : W := (d0 &&& f0)
def c1 : W := (d0 ||| f0)
def d1 : W := (d0 &&& g0)
def e1 : W := (d0 ||| g0)
def f1 : W := (e0 &&& f0)
def g1 : W := (e0 ||| f0)
def h1 : W := (e0 &&& g0)
def i1 : W := (e0 ||| g0)
def j1 : W := (f0 &&& g0)
def k1 : W := (f0 ||| g0)
def l1 : W := (b0 &&& r0)
def m1 : W := (b0 ||| r0)
def n1 : W := (b0 &&& s0)
def o1 : W := (b0 ||| s0)
def p1 : W := (b0 &&& t0)
def q1 : W := (b0 ||| t0)
def r1 : W := (b0 &&& u0)
def s1 : W := (b0 ||| u0)
def t1 : W := (b0 &&& v0)
def u1 : W := (b0 ||| v0)
def v1 : W := (b0 &&& w0)
def w1 : W := (b0 ||| w0)
def x1 : W := (b0 &&& x0)
def y1 : W := (b0 ||| x0)
def z1 : W := (b0 &&& y0)
def a2 : W := (b0 ||| y0)
def b2 : W := (b0 &&& z0)
def c2 : W := (b0 ||| z0)
def d2 : W := (b0 &&& a1)
def e2 : W := (b0 ||| a1)
def f2 : W := (b0 &&& b1)
def g2 : W := (b0 ||| b1)
def h2 : W := (b0 &&& c1)
def i2 : W := (b0 ||| c1)
def j2 : W := (b0 &&& d1)
def k2 : W := (b0 ||| d1)
def l2 : W := (b0 &&& e1)
def m2 : W := (b0 ||| e1)
def n2 : W := (b0 &&& f1)
def o2 : W := (b0 ||| f1)
def p2 : W := (b0 &&& g1)
def q2 : W := (b0 ||| g1)
def r2 : W := (b0 &&& h1)
def s2 : W := (b0 ||| h1)
def t2 : W := (b0 &&& i1)
def u2 : W := (b0 ||| i1)
def v2 : W := (b0 &&& j1)
def w2 : W := (b0 ||| j1)
def x2 : W := (b0 &&& k1)
def y2 : W := (b0 ||| k1)
def z2 : W := (c0 ||| j0)
def a3 : W := (c0 &&& k0)
def b3 : W := (c0 ||| l0)
def c3 : W := (c0 &&& m0)
def d3 : W := (c0 ||| n0)
def e3 : W := (c0 &&& o0)
def f3 : W := (c0 ||| p0)
def g3 : W := (c0 &&& q0)
def h3 : W := (c0 &&& z0)
def i3 : W := (c0 ||| z0)
def j3 : W := (c0 &&& a1)
def k3 : W := (c0 ||| a1)
def l3 : W := (c0 &&& b1)
def m3 : W := (c0 ||| b1)
def n3 : W := (c0 &&& c1)
def o3 : W := (c0 ||| c1)
def p3 : W := (c0 &&& d1)
def q3 : W := (c0 ||| d1)
def r3 : W := (c0 &&& e1)
def s3 : W := (c0 ||| e1)
def t3 : W := (c0 &&& f1)
def u3 : W := (c0 ||| f1)
def v3 : W := (c0 &&& g1)
def w3 : W := (c0 ||| g1)
def x3 : W := (c0 &&& h1)
def y3 : W := (c0 ||| h1)
def z3 : W := (c0 &&& i1)
def a4 : W := (c0 ||| i1)
def b4 : W := (c0 &&& j1)
def c4 : W := (c0 ||| j1)
def d4 : W := (c0 &&& k1)
def e4 : W := (c0 ||| k1)
def f4 : W := (d0 ||| h0)
def g4 : W := (d0 &&& i0)
def h4 : W := (d0 ||| l0)
def i4 : W := (d0 &&& m0)
def j4 : W := (d0 ||| n0)
def k4 : W := (d0 &&& o0)
def l4 : W := (d0 ||| p0)
def m4 : W := (d0 &&& q0)
def n4 : W := (d0 ||| t0)
def o4 : W := (d0 &&& u0)
def p4 : W := (d0 ||| v0)
def q4 : W := (d0 &&& w0)
def r4 : W := (d0 ||| x0)
def s4 : W := (d0 &&& y0)
def t4 : W := (d0 &&& f1)
def u4 : W := (d0 ||| f1)
def v4 : W := (d0 &&& g1)
def w4 : W := (d0 ||| g1)
def x4 : W := (d0 &&& h1)
def y4 : W := (d0 ||| h1)
def z4 : W := (d0 &&& i1)
def a5 : W := (d0 ||| i1)
def b5 : W := (d0 &&& j1)
def c5 : W := (d0 ||| j1)
def d5 : W := (d0 &&& k1)
def e5 : W := (d0 ||| k1)
def f5 : W := (e0 ||| h0)
def g5 : W := (e0 &&& i0)
def h5 : W := (e0 ||| j0)
def i5 : W := (e0 &&& k0)
def j5 : W := (e0 ||| n0)
def k5 : W := (e0 &&& o0)
def l5 : W := (e0 ||| p0)
def m5 : W := (e0 &&& q0)
def n5 : W := (e0 ||| r0)
def o5 : W := (e0 &&& s0)
def p5 : W := (e0 ||| v0)
def q5 : W := (e0 &&& w0)
def r5 : W := (e0 ||| x0)
def s5 : W := (e0 &&& y0)
def t5 : W := (e0 ||| b1)
def u5 : W := (e0 &&& c1)
def v5 : W := (e0 ||| d1)
def w5 : W := (e0 &&& e1)
def x5 : W := (e0 ||| j1)
def y5 : W := (e0 &&& k1)
def z5 : W := (e0 ||| k1)
def a6 : W := (f0 ||| h0)
def b6 : W := (f0 &&& i0)
def c6 : W := (f0 ||| j0)
def d6 : W := (f0 &&& k0)
def e6 : W := (f0 ||| l0)
def f6 : W := (f0 &&& m0)
def g6 : W := (f0 ||| p0)
def h6 : W := (f0 &&& q0)
def i6 : W := (f0 ||| r0)
def j6 : W := (f0 &&& s0)
def k6 : W := (f0 ||| t0)
def l6 : W := (f0 &&& u0)
def m6 : W := (f0 ||| x0)
def n6 : W := (f0 &&& y0)
def o6 : W := (f0 ||| z0)
def p6 : W := (f0 &&& a1)
def q6 : W := (f0 ||| d1)
def r6 : W := (f0 &&& e1)
def s6 : W := (f0 ||| h1)
def t6 : W := (f0 &&& i1)
def u6 : W := (g0 ||| h0)
def v6 : W := (g0 &&& i0)
def w6 : W := (g0 ||| j0)
def x6 : W := (g0 &&& k0)
def y6 : W := (g0 ||| l0)
def z6 : W := (g0 &&& m0)
def a7 : W := (g0 ||| n0)
def b7 : W := (g0 &&& o0)
def c7 : W := (g0 ||| r0)
def d7 : W := (g0 &&& s0)
def e7 : W := (g0 ||| t0)
def f7 : W := (g0 &&& u0)
def g7 : W := (g0 ||| v0)
def h7 : W := (g0 &&& w0)
def i7 : W := (g0 ||| z0)
def j7 : W := (g0 &&& a1)
def k7 : W := (g0 ||| b1)
def l7 : W := (g0 &&& c1)
def m7 : W := (g0 ||| f1)
def n7 : W := (g0 &&& g1)
def o7 : W := (h0 &&& z0)
def p7 : W := (h0 ||| z0)
def q7 : W := (h0 &&& a1)
def r7 : W := (h0 ||| a1)
def s7 : W := (h0 &&& b1)
def t7 : W := (h0 ||| b1)
def u7 : W := (h0 &&& c1)
def v7 : W := (h0 ||| c1)
def w7 : W := (h0 ||| d1)
def x7 : W := (h0 &&& e1)
def y7 : W := (h0 ||| e1)
def z7 : W := (h0 &&& f1)
def a8 : W := (h0 ||| f1)
def b8 : W := (h0 &&& g1)
def c8 : W := (h0 ||| g1)
def d8 : W := (h0 &&& h1)
def e8 : W := (h0 ||| h1)
def f8 : W := (h0 &&& i1)
def g8 : W := (h0 ||| i1)
def h8 : W := (h0 &&& j1)
def i8 : W := (h0 ||| j1)
def j8 : W := (h0 &&& k1)
def k8 : W := (h0 ||| k1)
def l8 : W := (i0 &&& z0)
def m8 : W := (i0 ||| z0)
def n8 : W := (i0 &&& a1)
def o8 : W := (i0 ||| a1)
def p8 : W := (i0 &&& b1)
def q8 : W := (i0 ||| b1)
def r8 : W := (i0 &&& c1)
def s8 : W := (i0 ||| c1)
def t8 : W := (i0 &&& d1)
def u8 : W := (i0 ||| d1)
def v8 : W := (i0 &&& e1)
def w8 : W := (i0 ||| e1)
def x8 : W := (i0 &&& f1)
def y8 : W := (i0 ||| f1)
def z8 : W := (i0 &&& g1)
def a9 : W := (i0 ||| g1)
def b9 : W := (i0 &&& h1)
def c9 : W := (i0 ||| h1)
def d9 : W := (i0 &&& i1)
def e9 : W := (i0 ||| i1)
def f9 : W := (i0 &&& j1)
def g9 : W := (i0 ||| j1)
def h9 : W := (i0 &&& k1)
def i9 : W := (i0 ||| k1)
def j9 : W := (j0 ||| t0)
def k9 : W := (j0 &&& u0)
def l9 : W := (j0 ||| u0)
def m9 : W := (j0 ||| v0)
def n9 : W := (j0 &&& w0)
def o9 : W := (j0 ||| w0)
def p9 : W := (j0 ||| x0)
def q9 : W := (j0 &&& y0)
def r9 : W := (j0 ||| y0)
def s9 : W := (j0 &&& f1)
def t9 : W := (j0 ||| f1)
def u9 : W := (j0 &&& g1)
def v9 : W := (j0 ||| g1)
def w9 : W := (j0 &&& h1)
def x9 : W := (j0 ||| h1)
def y9 : W := (j0 &&& i1)
def z9 : W := (j0 ||| i1)
def a10 : W := (j0 ||| j1)
def b10 : W := (j0 &&& k1)
def c10 : W := (j0 ||| k1)
def d10 : W := (k0 &&& t0)
def e10 : W := (k0 ||| t0)
def f10 : W := (k0 &&& u0)
def g10 : W := (k0 &&& v0)
def h10 : W := (k0 ||| v0)
def i10 : W := (k0 &&& w0)
def j10 : W := (k0 &&& x0)
def k10 : W := (k0 ||| x0)
def l10 : W := (k0 &&& y0)
def m10 : W := (k0 &&& f1)
def n10 : W := (k0 ||| f1)
def o10 : W := (k0 &&& g1)
def p10 : W := (k0 ||| g1)
def q10 : W := (k0 &&& h1)
def r10 : W := (k0 ||| h1)
def s10 : W := (k0 &&& i1)
def t10 : W := (k0 ||| i1)
def u10 : W := (k0 &&& j1)
def v10 : W := (k0 ||| j1)
def w10 : W := (k0 &&& k1)
def x10 : W := (k0 ||| k1)
def y10 : W := (l0 ||| r0)
def z10 : W := (l0 &&& s0)
def a11 : W := (l0 ||| s0)
def b11 : W := (l0 ||| v0)
def c11 : W := (l0 &&& w0)
def d11 : W := (l0 ||| w0)
def e11 : W := (l0 ||| x0)
def f11 : W := (l0 &&& y0)
def g11 : W := (l0 ||| y0)
def h11 : W := (l0 ||| b1)
def i11 : W := (l0 &&& c1)
def j11 : W := (l0 ||| c1)
def k11 : W := (l0 ||| d1)
def l11 : W := (l0 &&& e1)
def m11 : W := (l0 ||| e1)
def n11 : W := (l0 ||| j1)
def o11 : W := (l0 &&& k1)
def p11 : W := (l0 ||| k1)
def q11 : W := (m0 &&& r0)
def r11 : W := (m0 ||| r0)
def s11 : W := (m0 &&& s0)
def t11 : W := (m0 &&& v0)
def u11 : W := (m0 ||| v0)
def v11 : W := (m0 &&& w0)
def w11 : W := (m0 &&& x0)
def x11 : W := (m0 ||| x0)
def y11 : W := (m0 &&& y0)
def z11 : W := (m0 &&& b1)
def a12 : W := (m0 ||| b1)
def b12 : W := (m0 &&& c1)
def c12 : W := (m0 &&& d1)
def d12 : W := (m0 ||| d1)
def e12 : W := (m0 &&& e1)
def f12 : W := (m0 ||| j1)
def g12 : W := (m0 &&& k1)
def h12 : W := (m0 ||| k1)
def i12 : W := (n0 ||| r0)
def j12 : W := (n0 &&& s0)
def k12 : W := (n0 ||| s0)
def l12 : W := (n0 ||| t0)
def m12 : W := (n0 &&& u0)
def n12 : W := (n0 ||| u0)
def o12 : W := (n0 ||| x0)
def p12 : W := (n0 &&& y0)
def q12 : W := (n0 ||| y0)
def r12 : W := (n0 ||| z0)
def s12 : W := (n0 &&& a1)
def t12 : W := (n0 ||| a1)
def u12 : W := (n0 ||| d1)
def v12 : W := (n0 &&& e1)
def w12 : W := (n0 ||| e1)
def x12 : W := (n0 ||| h1)
def y12 : W := (n0 &&& i1)
def z12 : W := (n0 ||| i1)
def a13 : W := (o0 &&& r0)
def b13 : W := (o0 ||| r0)
def c13 : W := (o0 &&& s0)
def d13 : W := (o0 &&& t0)
def e13 : W := (o0 ||| t0)
def f13 : W := (o0 &&& u0)
def g13 : W := (o0 &&& x0)
def h13 : W := (o0 ||| x0)
def i13 : W := (o0 &&& y0)
def j13 : W := (o0 &&& z0)
def k13 : W := (o0 ||| z0)
def l13 : W := (o0 &&& a1)
def m13 : W := (o0 &&& d1)
def n13 : W := (o0 ||| d1)
def o13 : W := (o0 &&& e1)
def p13 : W := (o0 ||| h1)
def q13 : W := (o0 &&& i1)
def r13 : W := (p0 ||| r0)
def s13 : W := (p0 &&& s0)
def t13 : W := (p0 ||| s0)
def u13 : W := (p0 ||| t0)
def v13 : W := (p0 &&& u0)
def w13 : W := (p0 ||| u0)
def x13 : W := (p0 ||| v0)
def y13 : W := (p0 &&& w0)
def z13 : W := (p0 ||| w0)
def a14 : W := (p0 ||| z0)
def b14 : W := (p0 &&& a1)
def c14 : W := (p0 ||| a1)
def d14 : W := (p0 ||| b1)
def e14 : W := (p0 &&& c1)
def f14 : W := (p0 ||| c1)
def g14 : W := (p0 ||| f1)
def h14 : W := (p0 &&& g1)
def i14 : W := (p0 ||| g1)
def j14 : W := (q0 &&& r0)
def k14 : W := (q0 ||| r0)
def l14 : W := (q0 &&& s0)
def m14 : W := (q0 &&& t0)
def n14 : W := (q0 ||| t0)
def o14 : W := (q0 &&& u0)
def p14 : W := (q0 &&& v0)
def q14 : W := (q0 ||| v0)
def r14 : W := (q0 &&& w0)
def s14 : W := (q0 &&& z0)
def t14 : W := (q0 ||| z0)
def u14 : W := (q0 &&& a1)
def v14 : W := (q0 &&& b1)
def w14 : W := (q0 ||| b1)
def x14 : W := (q0 &&& c1)
def y14 : W := (q0 ||| f1)
def z14 : W := (q0 &&& g1)
def a15 : W := (r0 &&& f1)
def b15 : W := (r0 ||| f1)
def c15 : W := (r0 &&& g1)
def d15 : W := (r0 ||| g1)
def e15 : W := (r0 ||| h1)
def f15 : W := (r0 &&& i1)
def g15 : W := (r0 ||| i1)
def h15 : W := (r0 &&& j1)
def i15 : W := (r0 ||| j1)
def j15 : W := (r0 &&& k1)
def k15 : W := (r0 ||| k1)
def l15 : W := (s0 &&& f1)
def m15 : W := (s0 ||| f1)
def n15 : W := (s0 &&& g1)
def o15 : W := (s0 ||| g1)
def p15 : W := (s0 &&& h1)
def q15 : W := (s0 ||| h1)
def r15 : W := (s0 &&& i1)
def s15 : W := (s0 ||| i1)
def t15 : W := (s0 &&& j1)
def u15 : W := (s0 ||| j1)
def v15 : W := (s0 &&& k1)
def w15 : W := (s0 ||| k1)
def x15 : W := (t0 ||| b1)
def y15 : W := (t0 &&& c1)
def z15 : W := (t0 ||| c1)
def a16 : W := (t0 ||| d1)
def b16 : W := (t0 &&& e1)
def c16 : W := (t0 ||| e1)
def d16 : W := (t0 ||| j1)
def e16 : W := (t0 &&& k1)
def f16 : W := (t0 ||| k1)
def g16 : W := (u0 &&& b1)
def h16 : W := (u0 ||| b1)
def i16 : W := (u0 &&& c1)
def j16 : W := (u0 &&& d1)
def k16 : W := (u0 ||| d1)
def l16 : W := (u0 &&& e1)
def m16 : W := (u0 ||| j1)
def n16 : W := (u0 &&& k1)
def o16 : W := (u0 ||| k1)
def p16 : W := (v0 ||| z0)
def q16 : W := (v0 &&& a1)
def r16 : W := (v0 ||| a1)
def s16 : W := (v0 ||| d1)
def t16 : W := (v0 &&& e1)
def u16 : W := (v0 ||| e1)
def v16 : W := (v0 ||| h1)
def w16 : W := (v0 &&& i1)
def x16 : W := (v0 ||| i1)
def y16 : W := (w0 &&& z0)
def z16 : W := (w0 ||| z0)
def a17 : W := (w0 &&& a1)
def b17 : W := (w0 &&& d1)
def c17 : W := (w0 ||| d1)
def d17 : W := (w0 &&& e1)
def e17 : W := (w0 ||| h1)
def f17 : W := (w0 &&& i1)
def g17 : W := (x0 ||| z0)
def h17 : W := (x0 &&& a1)
def i17 : W := (x0 ||| a1)
def j17 : W := (x0 ||| b1)
def k17 : W := (x0 &&& c1)
def l17 : W := (x0 ||| c1)
def m17 : W := (x0 ||| f1)
def n17 : W := (x0 &&& g1)
def o17 : W := (x0 ||| g1)
def p17 : W := (y0 &&& z0)
def q17 : W := (y0 ||| z0)
def r17 : W := (y0 &&& a1)
def s17 : W := (y0 &&& b1)
def t17 : W := (y0 ||| b1)
def u17 : W := (y0 &&& c1)
def v17 : W := (y0 ||| f1)
def w17 : W := (y0 &&& g1)
def x17 : W := (z0 ||| j1)
def y17 : W := (z0 &&& k1)
def z17 : W := (z0 ||| k1)
def a18 : W := (a1 ||| j1)
def b18 : W := (a1 &&& k1)
def c18 : W := (a1 ||| k1)
def d18 : W := (b1 ||| h1)
def e18 : W := (b1 &&& i1)
def f18 : W := (b1 ||| i1)
def g18 : W := (c1 ||| h1)
def h18 : W := (c1 &&& i1)
def i18 : W := (d1 ||| f1)
def j18 : W := (d1 &&& g1)
def k18 : W := (d1 ||| g1)
def l18 : W := (e1 ||| f1)
def m18 : W := (e1 &&& g1)
def n18 : W := (b0 ||| h3)
def o18 : W := (b0 &&& i3)
def p18 : W := (b0 ||| j3)
def q18 : W := (b0 &&& k3)
def r18 : W := (b0 ||| l3)
def s18 : W := (b0 &&& m3)
def t18 : W := (b0 ||| n3)
def u18 : W := (b0 &&& o3)
def v18 : W := (b0 ||| p3)
def w18 : W := (b0 &&& q3)
def x18 : W := (b0 ||| r3)
def y18 : W := (b0 &&& s3)
def z18 : W := (b0 ||| t3)
def a19 : W := (b0 &&& u3)
def b19 : W := (b0 ||| v3)
def c19 : W := (b0 &&& w3)
def d19 : W := (b0 ||| x3)
def e19 : W := (b0 &&& y3)
def f19 : W := (b0 ||| z3)
def g19 : W := (b0 &&& a4)
def h19 : W := (b0 ||| b4)
def i19 : W := (b0 &&& c4)
def j19 : W := (b0 ||| d4)
def k19 : W := (b0 &&& e4)
def l19 : W := (b0 &&& n4)
def m19 : W := (b0 ||| o4)
def n19 : W := (b0 &&& p4)
def o19 : W := (b0 ||| q4)
def p19 : W := (b0 &&& r4)
def q19 : W := (b0 ||| s4)
def r19 : W := (b0 ||| t4)
def s19 : W := (b0 &&& u4)
def t19 : W := (b0 ||| v4)
def u19 : W := (b0 &&& w4)
def v19 : W := (b0 ||| x4)
def w19 : W := (b0 &&& y4)
def x19 : W := (b0 ||| z4)
def y19 : W := (b0 &&& a5)
def z19 : W := (b0 ||| b5)
def a20 : W := (b0 &&& c5)
def b20 : W := (b0 ||| d5)
def c20 : W := (b0 &&& e5)
def d20 : W := (b0 &&& n5)
def e20 : W := (b0 ||| o5)
def f20 : W := (b0 &&& p5)
def g20 : W := (b0 ||| q5)
def h20 : W := (b0 &&& r5)
def i20 : W := (b0 ||| s5)
def j20 : W := (b0 &&& t5)
def k20 : W := (b0 ||| u5)
def l20 : W := (b0 &&& v5)
def m20 : W := (b0 ||| w5)
def n20 : W := (b0 &&& x5)
def o20 : W := (b0 ||| y5)
def p20 : W := (b0 &&& z5)
def q20 : W := (b0 &&& i6)
def r20 : W := (b0 ||| j6)
def s20 : W := (b0 &&& k6)
def t20 : W := (b0 ||| l6)
def u20 : W := (b0 &&& m6)
def v20 : W := (b0 ||| n6)
def w20 : W := (b0 &&& o6)
def x20 : W := (b0 ||| p6)
def y20 : W := (b0 &&& q6)
def z20 : W := (b0 ||| r6)
def a21 : W := (b0 &&& s6)
def b21 : W := (b0 ||| t6)
def c21 : W := (b0 &&& c7)
def d21 : W := (b0 ||| d7)
def e21 : W := (b0 &&& e7)
def f21 : W := (b0 ||| f7)
def g21 : W := (b0 &&& g7)
def h21 : W := (b0 ||| h7)
def i21 : W := (b0 &&& i7)
def j21 : W := (b0 ||| j7)
def k21 : W := (b0 &&& k7)
def l21 : W := (b0 ||| l7)
def m21 : W := (b0 &&& m7)
def n21 : W := (b0 ||| n7)
def o21 : W := (b0 &&& d17)
def p21 : W := (c0 ||| b2)
def q21 : W := (c0 &&& c2)
def r21 : W := (c0 ||| d2)
def s21 : W := (c0 &&& e2)
def t21 : W := (c0 ||| f2)
def u21 : W := (c0 &&& g2)
def v21 : W := (c0 ||| h2)
def w21 : W := (c0 &&& i2)
def x21 : W := (c0 ||| j2)
def y21 : W := (c0 &&& k2)
def z21 : W := (c0 ||| l2)
def a22 : W := (c0 &&& m2)
def b22 : W := (c0 ||| n2)
def c22 : W := (c0 &&& o2)
def d22 : W := (c0 ||| p2)
def e22 : W := (c0 &&& q2)
def f22 : W := (c0 ||| r2)
def g22 : W := (c0 &&& s2)
def h22 : W := (c0 ||| t2)
def i22 : W := (c0 &&& u2)
def j22 : W := (c0 ||| v2)
def k22 : W := (c0 &&& w2)
def l22 : W := (c0 ||| x2)
def m22 : W := (c0 &&& y2)
def n22 : W := (c0 &&& h4)
def o22 : W := (c0 ||| i4)
def p22 : W := (c0 &&& j4)
def q22 : W := (c0 ||| k4)
def r22 : W := (c0 &&& l4)
def s22 : W := (c0 ||| m4)
def t22 : W := (c0 ||| t4)
def u22 : W := (c0 &&& u4)
def v22 : W := (c0 ||| v4)
def w22 : W := (c0 &&& w4)
def x22 : W := (c0 ||| x4)
def y22 : W := (c0 &&& y4)
def z22 : W := (c0 ||| z4)
def a23 : W := (c0 &&& a5)
def b23 : W := (c0 ||| b5)
def c23 : W := (c0 &&& c5)
def d23 : W := (c0 ||| d5)
def e23 : W := (c0 &&& e5)
def f23 : W := (c0 &&& h5)
def g23 : W := (c0 ||| i5)
def h23 : W := (c0 &&& j5)
def i23 : W := (c0 ||| k5)
def j23 : W := (c0 &&& l5)
def k23 : W := (c0 ||| m5)
def l23 : W := (c0 &&& t5)
def m23 : W := (c0 ||| u5)
def n23 : W := (c0 &&& v5)
def o23 : W := (c0 ||| w5)
def p23 : W := (c0 &&& x5)
def q23 : W := (c0 ||| y5)
def r23 : W := (c0 &&& z5)
def s23 : W := (c0 &&& c6)
def t23 : W := (c0 ||| d6)
def u23 : W := (c0 &&& e6)
def v23 : W := (c0 ||| f6)
def w23 : W := (c0 &&& g6)
def x23 : W := (c0 ||| h6)
def y23 : W := (c0 &&& o6)
def z23 : W := (c0 ||| p6)
def a24 : W := (c0 &&& q6)
def b24 : W := (c0 ||| r6)
def c24 : W := (c0 &&& s6)
def d24 : W := (c0 ||| t6)
def e24 : W := (c0 &&& w6)
def f24 : W := (c0 ||| x6)
def g24 : W := (c0 &&& y6)
def h24 : W := (c0 ||| z6)
def i24 : W := (c0 &&& a7)
def j24 : W := (c0 ||| b7)
def k24 : W := (c0 &&& i7)
def l24 : W := (c0 ||| j7)
def m24 : W := (c0 &&& k7)
def n24 : W := (c0 ||| l7)
def o24 : W := (c0 &&& m7)
def p24 : W := (c0 ||| n7)
def q24 : W := (c0 ||| z9)
def r24 : W := (d0 ||| p1)
def s24 : W := (d0 &&& q1)
def t24 : W := (d0 ||| r1)
def u24 : W := (d0 &&& s1)
def v24 : W := (d0 ||| t1)
def w24 : W := (d0 &&& u1)
def x24 : W := (d0 ||| v1)
def y24 : W := (d0 &&& w1)
def z24 : W := (d0 ||| x1)
def a25 : W := (d0 &&& y1)
def b25 : W := (d0 ||| z1)
def c25 : W := (d0 &&& a2)
def d25 : W := (d0 ||| n2)
def e25 : W := (d0 &&& o2)
def f25 : W := (d0 ||| p2)
def g25 : W := (d0 &&& q2)
def h25 : W := (d0 ||| r2)
def i25 : W := (d0 &&& s2)
def j25 : W := (d0 ||| t2)
def k25 : W := (d0 &&& u2)
def l25 : W := (d0 ||| v2)
def m25 : W := (d0 &&& w2)
def n25 : W := (d0 ||| x2)
def o25 : W := (d0 &&& y2)
def p25 : W := (d0 &&& b3)
def q25 : W := (d0 ||| c3)
def r25 : W := (d0 &&& d3)
def s25 : W := (d0 ||| e3)
def t25 : W := (d0 &&& f3)
def u25 : W := (d0 ||| g3)
def v25 : W := (d0 ||| t3)
def w25 : W := (d0 &&& u3)
def x25 : W := (d0 ||| v3)
def y25 : W := (d0 &&& w3)
def z25 : W := (d0 ||| x3)
def a26 : W := (d0 &&& y3)
def b26 : W := (d0 ||| z3)
def c26 : W := (d0 &&& a4)
def d26 : W := (d0 ||| b4)
def e26 : W := (d0 &&& c4)
def f26 : W := (d0 ||| d4)
def g26 : W := (d0 &&& e4)
def h26 : W := (d0 &&& f5)
def i26 : W := (d0 ||| g5)
def j26 : W := (d0 &&& j5)
def k26 : W := (d0 ||| k5)
def l26 : W := (d0 &&& l5)
def m26 : W := (d0 ||| m5)
def n26 : W := (d0 &&& p5)
def o26 : W := (d0 ||| q5)
def p26 : W := (d0 &&& r5)
def q26 : W := (d0 ||| s5)
def r26 : W := (d0 &&& x5)
def s26 : W := (d0 ||| y5)
def t26 : W := (d0 &&& z5)
def u26 : W := (d0 &&& a6)
def v26 : W := (d0 ||| b6)
def w26 : W := (d0 &&& e6)
def x26 : W := (d0 ||| f6)
def y26 : W := (d0 &&& g6)
def z26 : W := (d0 ||| h6)
def a27 : W := (d0 &&& k6)
def b27 : W := (d0 ||| l6)
def c27 : W := (d0 &&& m6)
def d27 : W := (d0 ||| n6)
def e27 : W := (d0 &&& s6)
def f27 : W := (d0 ||| t6)
def g27 : W := (d0 &&& u6)
def h27 : W := (d0 ||| v6)
def i27 : W := (d0 &&& y6)
def j27 : W := (d0 ||| z6)
def k27 : W := (d0 &&& a7)
def l27 : W := (d0 ||| b7)
def m27 : W := (d0 &&& e7)
def n27 : W := (d0 ||| f7)
def o27 : W := (d0 &&& g7)
def p27 : W := (d0 ||| h7)
def q27 : W := (d0 &&& m7)
def r27 : W := (d0 ||| n7)
def s27 : W := (d0 &&& v11)
def t27 : W := (d0 &&& r14)
def u27 : W := (e0 ||| l1)
def v27 : W := (e0 &&& m1)
def w27 : W := (e0 ||| n1)
def x27 : W := (e0 &&& o1)
def y27 : W := (e0 ||| t1)
def z27 : W := (e0 &&& u1)
def a28 : W := (e0 ||| v1)
def b28 : W := (e0 &&& w1)
def c28 : W := (e0 ||| x1)
def d28 : W := (e0 &&& y1)
def e28 : W := (e0 ||| z1)
def f28 : W := (e0 &&& a2)
def g28 : W := (e0 ||| f2)
def h28 : W := (e0 &&& g2)
def i28 : W := (e0 ||| h2)
def j28 : W := (e0 &&& i2)
def k28 : W := (e0 ||| j2)
def l28 : W := (e0 &&& k2)
def m28 : W := (e0 ||| l2)
def n28 : W := (e0 &&& m2)
def o28 : W := (e0 ||| v2)
def p28 : W := (e0 ||| x2)
def q28 : W := (e0 &&& y2)
def r28 : W := (e0 &&& z2)
def s28 : W := (e0 ||| a3)
def t28 : W := (e0 &&& d3)
def u28 : W := (e0 ||| e3)
def v28 : W := (e0 &&& f3)
def w28 : W := (e0 ||| g3)
def x28 : W := (e0 ||| l3)
def y28 : W := (e0 &&& m3)
def z28 : W := (e0 ||| n3)
def a29 : W := (e0 &&& o3)
def b29 : W := (e0 ||| p3)
def c29 : W := (e0 &&& q3)
def d29 : W := (e0 ||| r3)
def e29 : W := (e0 &&& s3)
def f29 : W := (e0 ||| b4)
def g29 : W := (e0 ||| d4)
def h29 : W := (e0 &&& e4)
def i29 : W := (e0 &&& f4)
def j29 : W := (e0 ||| g4)
def k29 : W := (e0 &&& j4)
def l29 : W := (e0 ||| k4)
def m29 : W := (e0 &&& l4)
def n29 : W := (e0 ||| m4)
def o29 : W := (e0 &&& p4)
def p29 : W := (e0 ||| q4)
def q29 : W := (e0 &&& r4)
def r29 : W := (e0 ||| s4)
def s29 : W := (e0 ||| b5)
def t29 : W := (e0 ||| d5)
def u29 : W := (e0 &&& e5)
def v29 : W := (e0 &&& a6)
def w29 : W := (e0 ||| b6)
def x29 : W := (e0 &&& c6)
def y29 : W := (e0 ||| d6)
def z29 : W := (e0 &&& g6)
def a30 : W := (e0 ||| h6)
def b30 : W := (e0 &&& i6)
def c30 : W := (e0 ||| j6)
def d30 : W := (e0 &&& m6)
def e30 : W := (e0 ||| n6)
def f30 : W := (e0 &&& q6)
def g30 : W := (e0 ||| r6)
def h30 : W := (e0 &&& u6)
def i30 : W := (e0 ||| v6)
def j30 : W := (e0 &&& w6)
def k30 : W := (e0 ||| x6)
def l30 : W := (e0 &&& a7)
def m30 : W := (e0 ||| b7)
def n30 : W := (e0 &&& c7)
def o30 : W := (e0 ||| d7)
def p30 : W := (e0 &&& g7)
def q30 : W := (e0 ||| h7)
def r30 : W := (e0 &&& k7)
def s30 : W := (e0 ||| l7)
def t30 : W := (e0 ||| n9)
def u30 : W := (e0 ||| p9)
def v30 : W := (e0 ||| a10)
def w30 : W := (e0 ||| c10)
def x30 : W := (f0 ||| l1)
def y30 : W := (f0 &&& m1)
def z30 : W := (f0 ||| n1)
def a31 : W := (f0 &&& o1)
def b31 : W := (f0 ||| p1)
def c31 : W := (f0 &&& q1)
def d31 : W := (f0 ||| r1)
def e31 : W := (f0 &&& s1)
def f31 : W := (f0 ||| x1)
def g31 : W := (f0 &&& y1)
def h31 : W := (f0 ||| z1)
def i31 : W := (f0 &&& a2)
def j31 : W := (f0 ||| b2)
def k31 : W := (f0 &&& c2)
def l31 : W := (f0 ||| d2)
def m31 : W := (f0 &&& e2)
def n31 : W := (f0 ||| j2)
def o31 : W := (f0 &&& k2)
def p31 : W := (f0 ||| l2)
def q31 : W := (f0 &&& m2)
def r31 : W := (f0 ||| r2)
def s31 : W := (f0 ||| t2)
def t31 : W := (f0 &&& u2)
def u31 : W := (f0 &&& z2)
def v31 : W := (f0 ||| a3)
def w31 : W := (f0 &&& b3)
def x31 : W := (f0 ||| c3)
def y31 : W := (f0 &&& f3)
def z31 : W := (f0 ||| g3)
def a32 : W := (f0 ||| h3)
def b32 : W := (f0 &&& i3)
def c32 : W := (f0 ||| j3)
def d32 : W := (f0 &&& k3)
def e32 : W := (f0 ||| p3)
def f32 : W := (f0 &&& q3)
def g32 : W := (f0 ||| r3)
def h32 : W := (f0 &&& s3)
def i32 : W := (f0 ||| x3)
def j32 : W := (f0 ||| z3)
def k32 : W := (f0 &&& a4)
def l32 : W := (f0 &&& f4)
def m32 : W := (f0 ||| g4)
def n32 : W := (f0 &&& h4)
def o32 : W := (f0 ||| i4)
def p32 : W := (f0 &&& l4)
def q32 : W := (f0 ||| m4)
def r32 : W := (f0 &&& n4)
def s32 : W := (f0 ||| o4)
def t32 : W := (f0 &&& r4)
def u32 : W := (f0 ||| s4)
def v32 : W := (f0 ||| x4)
def w32 : W := (f0 ||| z4)
def x32 : W := (f0 &&& a5)
def y32 : W := (f0 &&& f5)
def z32 : W := (f0 ||| g5)
def a33 : W := (f0 &&& h5)
def b33 : W := (f0 ||| i5)
def c33 : W := (f0 &&& l5)
def d33 : W := (f0 ||| m5)
def e33 : W := (f0 &&& n5)
def f33 : W := (f0 ||| o5)
def g33 : W := (f0 &&& r5)
def h33 : W := (f0 ||| s5)
def i33 : W := (f0 &&& v5)
def j33 : W := (f0 ||| w5)
def k33 : W := (f0 &&& u6)
def l33 : W := (f0 ||| v6)
def m33 : W := (f0 &&& w6)
def n33 : W := (f0 ||| x6)
def o33 : W := (f0 &&& y6)
def p33 : W := (f0 ||| z6)
def q33 : W := (f0 &&& c7)
def r33 : W := (f0 ||| d7)
def s33 : W := (f0 &&& e7)
def t33 : W := (f0 ||| f7)
def u33 : W := (f0 &&& i7)
def v33 : W := (f0 ||| j7)
def w33 : W := (g0 ||| l1)
def x33 : W := (g0 &&& m1)
def y33 : W := (g0 ||| n1)
def z33 : W := (g0 &&& o1)
def a34 : W := (g0 ||| p1)
def b34 : W := (g0 &&& q1)
def c34 : W := (g0 ||| r1)
def d34 : W := (g0 &&& s1)
def e34 : W := (g0 ||| t1)
def f34 : W := (g0 &&& u1)
def g34 : W := (g0 ||| v1)
def h34 : W := (g0 &&& w1)
def i34 : W := (g0 ||| b2)
def j34 : W := (g0 &&& c2)
def k34 : W := (g0 ||| d2)
def l34 : W := (g0 &&& e2)
def m34 : W := (g0 ||| f2)
def n34 : W := (g0 &&& g2)
def o34 : W := (g0 ||| h2)
def p34 : W := (g0 &&& i2)
def q34 : W := (g0 ||| n2)
def r34 : W := (g0 ||| p2)
def s34 : W := (g0 &&& q2)
def t34 : W := (g0 &&& z2)
def u34 : W := (g0 ||| a3)
def v34 : W := (g0 &&& b3)
def w34 : W := (g0 ||| c3)
def x34 : W := (g0 &&& d3)
def y34 : W := (g0 ||| e3)
def z34 : W := (g0 ||| h3)
def a35 : W := (g0 &&& i3)
def b35 : W := (g0 ||| j3)
def c35 : W := (g0 &&& k3)
def d35 : W := (g0 ||| l3)
def e35 : W := (g0 &&& m3)
def f35 : W := (g0 ||| n3)
def g35 : W := (g0 &&& o3)
def h35 : W := (g0 ||| t3)
def i35 : W := (g0 ||| v3)
def j35 : W := (g0 &&& w3)
def k35 : W := (g0 &&& f4)
def l35 : W := (g0 ||| g4)
def m35 : W := (g0 &&& h4)
def n35 : W := (g0 ||| i4)
def o35 : W := (g0 &&& j4)
def p35 : W := (g0 ||| k4)
def q35 : W := (g0 &&& n4)
def r35 : W := (g0 ||| o4)
def s35 : W := (g0 &&& p4)
def t35 : W := (g0 ||| q4)
def u35 : W := (g0 ||| t4)
def v35 : W := (g0 ||| v4)
def w35 : W := (g0 &&& w4)
def x35 : W := (g0 &&& f5)
def y35 : W := (g0 ||| g5)
def z35 : W := (g0 &&& h5)
def a36 : W := (g0 ||| i5)
def b36 : W := (g0 &&& j5)
def c36 : W := (g0 ||| k5)
def d36 : W := (g0 &&& n5)
def e36 : W := (g0 ||| o5)
def f36 : W := (g0 &&& p5)
def g36 : W := (g0 ||| q5)
def h36 : W := (g0 &&& t5)
def i36 : W := (g0 ||| u5)
def j36 : W := (g0 &&& a6)
def k36 : W := (g0 ||| b6)
def l36 : W := (g0 &&& c6)
def m36 : W := (g0 ||| d6)
def n36 : W := (g0 &&& e6)
def o36 : W := (g0 ||| f6)
def p36 : W := (g0 &&& i6)
def q36 : W := (g0 ||| j6)
def r36 : W := (g0 &&& k6)
def s36 : W := (g0 ||| l6)
def t36 : W := (g0 &&& o6)
def u36 : W := (g0 ||| p6)
def v36 : W := (g0 ||| n9)
def w36 : W := (j0 ||| u5)
def x36 : W := (m0 &&& q16)
def y36 : W := (r0 ||| d7)
def z36 : W := (w0 &&& u2)
def a37 : W := (w0 &&& l9)
def b37 : W := (k1 &&& z9)
def T0 : List W := [g0,f0]
def T1 : List W := [g0,x30]
def T2 : List W := [g0,i6]
def T3 : List W := [g0,n31]
def T4 : List W := [g0,g6]
def T5 : List W := [g0,o0]
def T6 : List W := [g0,s6]
def T7 : List W := [g0,g1]
def T8 : List W := [g0,m6]
def T9 : List W := [g0,g32]
def T10 : List W := [g0,w0]
def T11 : List W := [g0,q6]
def T12 : List W := [g0,c1]
def T13 : List W := [g0,k1]
def T14 : List W := [m34,f0]
def T15 : List W := [w33,f0]
def T16 : List W := [u6,f0]
def T17 : List W := [w6,f0]
def T18 : List W := [q34,f0]
def T19 : List W := [a7,f0]
def T20 : List W := [q0,f0]
def T21 : List W := [q0,w0]
def T22 : List W := [c5,f0]
def T23 : List W := [h35,f0]
def T24 : List W := [z34,f0]
def T25 : List W := [e7,f0]
def T26 : List W := [c7,f0]
def T27 : List W := [y0,f0]
def T28 : List W := [u35,f0]
def T29 : List W := [k7,f0]
def T30 : List W := [i7,f0]
def T31 : List W := [e1,f0]
def T32 : List W := [s3,f0]
def T33 : List W := [n14,f0]
def T34 : List W := [a2,f0]
def T35 : List W := [t14,f0]
def T36 : List W := [m2,f0]
def T37 : List W := [f0,i6]
def T38 : List W := [f0,c6]
def T39 : List W := [f0,g6]
def T40 : List W := [f0,o0]
def T41 : List W := [f0,x5]
def T42 : List W := [f0,g1]
def T43 : List W := [f0,f12]
def T44 : List W := [f0,q2]
def T45 : List W := [f0,m6]
def T46 : List W := [f0,w0]
def T47 : List W := [f0,z13]
def T48 : List W := [f0,w1]
def T49 : List W := [f0,w3]
def T50 : List W := [f0,q6]
def T51 : List W := [f0,c1]
def T52 : List W := [f0,i2]
def T53 : List W := [f0,w4]
def T54 : List W := [f0,c17]
def T55 : List W := [f0,o3]
def T56 : List W := [f0,m7]
def T57 : List W := [f0,k1]
def T58 : List W := [f0,y2]
def T59 : List W := [f0,i1]
def T60 : List W := [f0,a4]
def T61 : List W := [f0,z9]
def T62 : List W := [f0,u2]
def T63 : List W := [f0,a5]
def T64 : List W := [f0,e4]
def T65 : List W := [f0,e5]
def T66 : List W := [i6,w0]
def T67 : List W := [c6,w0]
def T68 : List W := [o0,w0]
def T69 : List W := [g1,w0]
def T70 : List W := [g1,k1]
def T71 : List W := [g1,i1]
def T72 : List W := [m6,w0]
def T73 : List W := [w0,w3]
def T74 : List W := [w0,c1]
def T75 : List W := [w0,o3]
def T76 : List W := [w0,m7]
def T77 : List W := [w0,k1]
def T78 : List W := [w0,i1]
def T79 : List W := [w0,u2]
def T80 : List W := [w0,e4]
def T81 : List W := [w0,e5]
def T82 : List W := [c1,k1]
def T83 : List W := [k1,i1]
def T84 : List W := [i1,u2]
def T85 : List W := e0::T0
def T86 : List W := e0::T1
def T87 : List W := [e0,g0,e32]
def T88 : List W := [e0,g0,a32]
def T89 : List W := e0::T2
def T90 : List W := [e0,g0,i32]
def T91 : List W := [e0,g0,r31]
def T92 : List W := [e0,g0,f31]
def T93 : List W := e0::T3
def T94 : List W := [e0,g0,c6]
def T95 : List W := e0::T4
def T96 : List W := [e0,g0,v32]
def T97 : List W := e0::T6
def T98 : List W := e0::T8
def T99 : List W := e0::T9
def T100 : List W := e0::T10
def T101 : List W := e0::T11
def T102 : List W := e0::T12
def T103 : List W := e0::T14
def T104 : List W := e0::T15
def T105 : List W := e0::T17
def T106 : List W := e0::T18
def T107 : List W := e0::T20
def T108 : List W := e0::T23
def T109 : List W := e0::T24
def T110 : List W := e0::T27
def T111 : List W := e0::T28
def T112 : List W := e0::T31
def T113 : List W := e0::T56
def T114 : List W := e0::T59
def T115 : List W := e0::T76
def T116 : List W := f29::T0
def T117 : List W := c28::T0
def T118 : List W := g28::T0
def T119 : List W := u27::T0
def T120 : List W := f5::T0
def T121 : List W := b29::T0
def T122 : List W := k28::T0
def T123 : List W := h5::T0
def T124 : List W := h5::T10
def T125 : List W := f6::T0
def T126 : List W := o2::T0
def T127 : List W := o28::T0
def T128 : List W := j5::T0
def T129 : List W := l5::T0
def T130 : List W := m28::T0
def T131 : List W := m0::T0
def T132 : List W := m0::T10
def T133 : List W := m0::T56
def T134 : List W := m0::T76
def T135 : List W := u3::T0
def T136 : List W := u3::T56
def T137 : List W := r5::T0
def T138 : List W := u0::T0
def T139 : List W := l9::T0
def T140 : List W := v23::T0
def T141 : List W := x11::T0
def T142 : List W := s1::T0
def T143 : List W := p6::T0
def T144 : List W := s29::T0
def T145 : List W := t5::T0
def T146 : List W := u4::T0
def T147 : List W := u4::T10
def T148 : List W := u4::T56
def T149 : List W := v5::T0
def T150 : List W := n29::T0
def T151 : List W := a1::T0
def T152 : List W := a1::T2
def T153 : List W := a1::T10
def T154 : List W := d12::T0
def T155 : List W := e2::T0
def T156 : List W := k3::T0
def T157 : List W := j1::T0
def T158 : List W := h7::T0
def T159 : List W := h6::T0
def T160 : List W := w2::T0
def T161 : List W := c4::T0
def T162 : List W := g0::T16
def T163 : List W := g0::T17
def T164 : List W := g0::T20
def T165 : List W := g0::T21
def T166 : List W := g0::T22
def T167 : List W := g0::T25
def T168 : List W := g0::T26
def T169 : List W := g0::T27
def T170 : List W := g0::T30
def T171 : List W := g0::T31
def T172 : List W := g0::T32
def T173 : List W := g0::T34
def T174 : List W := g0::T36
def T175 : List W := [g0,t6,f0]
def T176 : List W := [g0,t6,w0]
def T177 : List W := g0::T37
def T178 : List W := [g0,f0,a6]
def T179 : List W := g0::T38
def T180 : List W := g0::T39
def T181 : List W := g0::T40
def T182 : List W := [g0,f0,s6]
def T183 : List W := g0::T41
def T184 : List W := g0::T42
def T185 : List W := [g0,f0,v9]
def T186 : List W := g0::T43
def T187 : List W := g0::T44
def T188 : List W := g0::T45
def T189 : List W := g0::T46
def T190 : List W := g0::T47
def T191 : List W := g0::T48
def T192 : List W := [g0,f0,e17]
def T193 : List W := g0::T49
def T194 : List W := g0::T50
def T195 : List W := g0::T51
def T196 : List W := g0::T52
def T197 : List W := g0::T53
def T198 : List W := g0::T54
def T199 : List W := g0::T55
def T200 : List W := g0::T56
def T201 : List W := g0::T57
def T202 : List W := g0::T58
def T203 : List W := g0::T59
def T204 : List W := g0::T60
def T205 : List W := g0::T61
def T206 : List W := g0::T62
def T207 : List W := g0::T63
def T208 : List W := g0::T64
def T209 : List W := g0::T65
def T210 : List W := g0::T66
def T211 : List W := g0::T67
def T212 : List W := g0::T72
def T213 : List W := g0::T74
def T214 : List W := g0::T76
def T215 : List W := g0::T77
def T216 : List W := g0::T81
def T217 : List W := g0::T82
def T218 : List W := w6::T46
def T219 : List W := q0::T27
def T220 : List W := q0::T31
def T221 : List W := q0::T46
def T222 : List W := q0::T59
def T223 : List W := q0::T74
def T224 : List W := y0::T46
def T225 : List W := e1::T46
def T226 : List W := e1::T51
def T227 : List W := e1::T74
def T228 : List W := f0::T68
def T229 : List W := f0::T69
def T230 : List W := f0::T71
def T231 : List W := f0::T73
def T232 : List W := f0::T74
def T233 : List W := f0::T75
def T234 : List W := f0::T76
def T235 : List W := f0::T77
def T236 : List W := f0::T78
def T237 : List W := f0::T79
def T238 : List W := f0::T80
def T239 : List W := f0::T83
def T240 : List W := f0::T84
def T241 : List W := w0::T83
def T242 : List W := d1::T85
def T243 : List W := m4::T85
def T244 : List W := k25::T85
def T245 : List W := d0::T85
def T246 : List W := d0::T86
def T247 : List W := d0::T87
def T248 : List W := d0::T88
def T249 : List W := d0::T89
def T250 : List W := d0::T90
def T251 : List W := d0::T91
def T252 : List W := d0::T92
def T253 : List W := d0::T93
def T254 : List W := d0::T94
def T255 : List W := d0::T95
def T256 : List W := d0::T96
def T257 : List W := d0::T97
def T258 : List W := d0::T98
def T259 : List W := d0::T99
def T260 : List W := d0::T100
def T261 : List W := d0::T101
def T262 : List W := d0::T102
def T263 : List W := d0::T103
def T264 : List W := d0::T104
def T265 : List W := d0::T105
def T266 : List W := d0::T106
def T267 : List W := d0::T107
def T268 : List W := d0::T108
def T269 : List W := d0::T109
def T270 : List W := d0::T110
def T271 : List W := d0::T111
def T272 : List W := d0::T112
def T273 : List W := d0::T113
def T274 : List W := d0::T114
def T275 : List W := d0::T115
def T276 : List W := d0::T116
def T277 : List W := d0::T117
def T278 : List W := d0::T118
def T279 : List W := d0::T119
def T280 : List W := d0::T121
def T281 : List W := d0::T122
def T282 : List W := d0::T123
def T283 : List W := d0::T127
def T284 : List W := d0::T129
def T285 : List W := d0::T130
def T286 : List W := d0::T131
def T287 : List W := d0::T133
def T288 : List W := d0::T134
def T289 : List W := d0::T137
def T290 : List W := d0::T138
def T291 : List W := d0::T144
def T292 : List W := d0::T149
def T293 : List W := d0::T150
def T294 : List W := d0::T151
def T295 : List W := d0::T183
def T296 : List W := d0::T203
def T297 : List W := d26::T85
def T298 : List W := v25::T85
def T299 : List W := p4::T85
def T300 : List W := z25::T85
def T301 : List W := h25::T85
def T302 : List W := z24::T85
def T303 : List W := f4::T85
def T304 : List W := n4::T85
def T305 : List W := y4::T85
def T306 : List W := l25::T85
def T307 : List W := l4::T85
def T308 : List W := q3::T85
def T309 : List W := r4::T85
def T310 : List W := s0::T85
def T311 : List W := s0::T89
def T312 : List W := s0::T123
def T313 : List W := d25::T85
def T314 : List W := h4::T85
def T315 : List W := j4::T85
def T316 : List W := k0::T85
def T317 : List W := o1::T85
def T318 : List W := f1::T85
def T319 : List W := f1::T100
def T320 : List W := f1::T131
def T321 : List W := f1::T132
def T322 : List W := e0::T123
def T323 : List W := e0::T126
def T324 : List W := e0::T131
def T325 : List W := e0::T132
def T326 : List W := e0::T135
def T327 : List W := e0::T138
def T328 : List W := e0::T141
def T329 : List W := e0::T142
def T330 : List W := e0::T146
def T331 : List W := e0::T147
def T332 : List W := e0::T151
def T333 : List W := e0::T154
def T334 : List W := e0::T155
def T335 : List W := e0::T156
def T336 : List W := e0::T157
def T337 : List W := e0::T160
def T338 : List W := e0::T161
def T339 : List W := e0::T163
def T340 : List W := e0::T164
def T341 : List W := e0::T166
def T342 : List W := e0::T168
def T343 : List W := e0::T169
def T344 : List W := e0::T171
def T345 : List W := e0::T172
def T346 : List W := e0::g0::T33
def T347 : List W := e0::T173
def T348 : List W := e0::g0::T35
def T349 : List W := e0::T174
def T350 : List W := e0::T177
def T351 : List W := e0::T181
def T352 : List W := e0::T184
def T353 : List W := e0::T189
def T354 : List W := e0::T190
def T355 : List W := e0::T191
def T356 : List W := e0::T192
def T357 : List W := e0::T193
def T358 : List W := e0::T195
def T359 : List W := e0::T197
def T360 : List W := e0::T198
def T361 : List W := e0::T199
def T362 : List W := e0::T201
def T363 : List W := e0::T203
def T364 : List W := e0::T206
def T365 : List W := e0::T207
def T366 : List W := e0::T208
def T367 : List W := e0::T209
def T368 : List W := e0::T210
def T369 : List W := e0::T211
def T370 : List W := e0::T213
def T371 : List W := e0::T215
def T372 : List W := e0::T216
def T373 : List W := e0::T217
def T374 : List W := h5::T131
def T375 : List W := h5::T151
def T376 : List W := h5::T169
def T377 : List W := h5::T171
def T378 : List W := h5::T189
def T379 : List W := h5::T195
def T380 : List W := h5::T213
def T381 : List W := a28::T189
def T382 : List W := l5::T131
def T383 : List W := m28::T171
def T384 : List W := m0::T135
def T385 : List W := m0::T138
def T386 : List W := m0::T146
def T387 : List W := m0::T147
def T388 : List W := m0::T151
def T389 : List W := m0::T171
def T390 : List W := m0::T189
def T391 : List W := m0::T195
def T392 : List W := m0::T203
def T393 : List W := m0::T213
def T394 : List W := m0::T215
def T395 : List W := u3::T146
def T396 : List W := u0::T189
def T397 : List W := u0::T203
def T398 : List W := u4::T189
def T399 : List W := v5::T154
def T400 : List W := n29::T164
def T401 : List W := n29::T189
def T402 : List W := a1::T164
def T403 : List W := a1::T171
def T404 : List W := a1::T189
def T405 : List W := a1::T195
def T406 : List W := a1::T203
def T407 : List W := a1::T206
def T408 : List W := a1::T213
def T409 : List W := g0::T218
def T410 : List W := g0::T219
def T411 : List W := g0::T220
def T412 : List W := g0::T221
def T413 : List W := g0::T222
def T414 : List W := g0::T223
def T415 : List W := g0::T225
def T416 : List W := g0::T226
def T417 : List W := g0::T227
def T418 : List W := g0::T229
def T419 : List W := [g0,f0,w0,q30]
def T420 : List W := g0::T231
def T421 : List W := g0::T232
def T422 : List W := g0::T233
def T423 : List W := g0::T236
def T424 : List W := g0::T237
def T425 : List W := g0::T238
def T426 : List W := g0::T240
def T427 : List W := j0::T370
def T428 : List W := b0::T275
def T429 : List W := b0::T331
def T430 : List W := r0::T245
def T431 : List W := r0::T310
def T432 : List W := r3::T245
def T433 : List W := c0::T242
def T434 : List W := c0::T243
def T435 : List W := c0::T244
def T436 : List W := c0::T245
def T437 : List W := c0::T246
def T438 : List W := c0::T247
def T439 : List W := c0::T248
def T440 : List W := c0::T249
def T441 : List W := c0::T250
def T442 : List W := c0::T251
def T443 : List W := c0::T252
def T444 : List W := c0::T253
def T445 : List W := c0::T255
def T446 : List W := c0::T256
def T447 : List W := c0::T257
def T448 : List W := c0::T258
def T449 : List W := c0::T260
def T450 : List W := c0::T261
def T451 : List W := c0::T263
def T452 : List W := c0::T264
def T453 : List W := c0::T266
def T454 : List W := c0::T268
def T455 : List W := c0::T269
def T456 : List W := c0::T270
def T457 : List W := c0::T273
def T458 : List W := c0::T274
def T459 : List W := c0::T276
def T460 : List W := c0::T277
def T461 : List W := c0::T278
def T462 : List W := c0::T279
def T463 : List W := c0::T280
def T464 : List W := c0::T281
def T465 : List W := c0::T282
def T466 : List W := c0::T283
def T467 : List W := c0::T284
def T468 : List W := c0::T285
def T469 : List W := c0::T286
def T470 : List W := c0::T287
def T471 : List W := c0::T289
def T472 : List W := c0::T290
def T473 : List W := c0::T292
def T474 : List W := c0::T294
def T475 : List W := c0::T295
def T476 : List W := c0::T296
def T477 : List W := c0::T297
def T478 : List W := c0::T298
def T479 : List W := c0::T299
def T480 : List W := c0::T300
def T481 : List W := c0::T301
def T482 : List W := c0::T302
def T483 : List W := c0::T305
def T484 : List W := c0::T306
def T485 : List W := c0::T307
def T486 : List W := c0::T309
def T487 : List W := c0::T310
def T488 : List W := c0::T313
def T489 : List W := c0::T314
def T490 : List W := c0::T315
def T491 : List W := c0::T316
def T492 : List W := c0::T330
def T493 : List W := c0::T332
def T494 : List W := c0::T341
def T495 : List W := c0::T358
def T496 : List W := c0::T379
def T497 : List W := c0::T386
def T498 : List W := c0::T388
def T499 : List W := f22::T245
def T500 : List W := t21::T245
def T501 : List W := t22::T245
def T502 : List W := x21::T245
def T503 : List W := z2::T245
def T504 : List W := x22::T245
def T505 : List W := i3::T245
def T506 : List W := y3::T245
def T507 : List W := j22::T245
def T508 : List W := f3::T245
def T509 : List W := z18::T245
def T510 : List W := u1::T245
def T511 : List W := n18::T245
def T512 : List W := q1::T245
def T513 : List W := r19::T245
def T514 : List W := c2::T245
def T515 : List W := b22::T245
def T516 : List W := b3::T245
def T517 : List W := d3::T245
def T518 : List W := i0::T245
def T519 : List W := b1::T245
def T520 : List W := q4::T245
def T521 : List W := b23::T245
def T522 : List W := m3::T245
def T523 : List W := g2::T245
def T524 : List W := d1::T245
def T525 : List W := m4::T245
def T526 : List W := k2::T245
def T527 : List W := d0::T305
def T528 : List W := d0::T308
def T529 : List W := d0::T309
def T530 : List W := d0::T310
def T531 : List W := d0::T316
def T532 : List W := d0::T317
def T533 : List W := d0::T318
def T534 : List W := d0::T319
def T535 : List W := d0::T320
def T536 : List W := d0::T321
def T537 : List W := d0::T322
def T538 : List W := d0::e0::T125
def T539 : List W := d0::T323
def T540 : List W := d0::T324
def T541 : List W := d0::e0::m0::T2
def T542 : List W := d0::T326
def T543 : List W := d0::T327
def T544 : List W := d0::T328
def T545 : List W := d0::T329
def T546 : List W := d0::T332
def T547 : List W := d0::T333
def T548 : List W := d0::T335
def T549 : List W := d0::T336
def T550 : List W := d0::e0::T158
def T551 : List W := d0::e0::T159
def T552 : List W := d0::T337
def T553 : List W := d0::T338
def T554 : List W := d0::e0::T162
def T555 : List W := d0::T339
def T556 : List W := d0::T340
def T557 : List W := [d0,e0,g0,q0,i6]
def T558 : List W := d0::T342
def T559 : List W := d0::T343
def T560 : List W := d0::T344
def T561 : List W := d0::T345
def T562 : List W := d0::T346
def T563 : List W := d0::T347
def T564 : List W := d0::T348
def T565 : List W := d0::T349
def T566 : List W := d0::T350
def T567 : List W := d0::e0::T178
def T568 : List W := d0::e0::T179
def T569 : List W := d0::T351
def T570 : List W := d0::T352
def T571 : List W := d0::e0::T187
def T572 : List W := d0::T353
def T573 : List W := d0::T354
def T574 : List W := d0::T355
def T575 : List W := d0::T356
def T576 : List W := d0::T357
def T577 : List W := d0::T358
def T578 : List W := d0::T359
def T579 : List W := d0::T360
def T580 : List W := d0::T361
def T581 : List W := d0::T362
def T582 : List W := d0::e0::T202
def T583 : List W := d0::T363
def T584 : List W := d0::T364
def T585 : List W := d0::T365
def T586 : List W := d0::T366
def T587 : List W := d0::T367
def T588 : List W := d0::T368
def T589 : List W := d0::T369
def T590 : List W := d0::e0::T212
def T591 : List W := d0::T370
def T592 : List W := d0::T371
def T593 : List W := d0::T372
def T594 : List W := d0::T374
def T595 : List W := d0::T375
def T596 : List W := d0::T376
def T597 : List W := d0::T378
def T598 : List W := d0::T382
def T599 : List W := d0::T388
def T600 : List W := d0::T392
def T601 : List W := d0::T397
def T602 : List W := q3::T324
def T603 : List W := q3::T344
def T604 : List W := r4::T340
def T605 : List W := s0::T324
def T606 : List W := s0::T343
def T607 : List W := s0::T344
def T608 : List W := s0::T353
def T609 : List W := k0::T353
def T610 : List W := f1::T331
def T611 : List W := f1::T387
def T612 : List W := e0::T378
def T613 : List W := e0::T379
def T614 : List W := e0::T380
def T615 : List W := e0::o2::T146
def T616 : List W := e0::T381
def T617 : List W := e0::T386
def T618 : List W := e0::T387
def T619 : List W := e0::T388
def T620 : List W := e0::T389
def T621 : List W := e0::T390
def T622 : List W := e0::T393
def T623 : List W := e0::T395
def T624 : List W := e0::u4::T164
def T625 : List W := e0::T398
def T626 : List W := e0::T403
def T627 : List W := e0::T404
def T628 : List W := e0::T408
def T629 : List W := e0::T409
def T630 : List W := e0::g0::w6::T51
def T631 : List W := e0::T410
def T632 : List W := e0::T411
def T633 : List W := e0::T412
def T634 : List W := e0::T414
def T635 : List W := e0::T415
def T636 : List W := e0::T416
def T637 : List W := e0::T417
def T638 : List W := e0::T421
def T639 : List W := e0::T422
def T640 : List W := e0::T425
def T641 : List W := h5::T421
def T642 : List W := m0::T398
def T643 : List W := m0::T403
def T644 : List W := m0::T404
def T645 : List W := m0::T405
def T646 : List W := m0::T408
def T647 : List W := m0::T423
def T648 : List W := j0::T436
def T649 : List W := j0::T465
def T650 : List W := j0::T495
def T651 : List W := j0::T572
def T652 : List W := n1::T436
def T653 : List W := l2::T436
def T654 : List W := x0::T436
def T655 : List W := d2::T436
def T656 : List W := n0::T436
def T657 : List W := v1::T436
def T658 : List W := v1::T572
def T659 : List W := h2::T436
def T660 : List W := b0::T432
def T661 : List W := b0::T436
def T662 : List W := b0::T437
def T663 : List W := b0::T438
def T664 : List W := b0::T440
def T665 : List W := b0::T441
def T666 : List W := b0::T442
def T667 : List W := b0::T443
def T668 : List W := b0::T444
def T669 : List W := b0::T445
def T670 : List W := b0::T446
def T671 : List W := b0::T447
def T672 : List W := b0::T448
def T673 : List W := b0::T450
def T674 : List W := b0::T451
def T675 : List W := b0::T452
def T676 : List W := b0::T453
def T677 : List W := b0::T457
def T678 : List W := b0::T459
def T679 : List W := b0::T460
def T680 : List W := b0::T461
def T681 : List W := b0::T462
def T682 : List W := b0::T463
def T683 : List W := b0::T464
def T684 : List W := b0::T465
def T685 : List W := b0::T466
def T686 : List W := b0::T467
def T687 : List W := b0::T469
def T688 : List W := b0::T471
def T689 : List W := b0::T473
def T690 : List W := b0::T475
def T691 : List W := b0::T477
def T692 : List W := b0::T480
def T693 : List W := b0::T481
def T694 : List W := b0::T482
def T695 : List W := b0::T483
def T696 : List W := b0::T484
def T697 : List W := b0::T485
def T698 : List W := b0::T486
def T699 : List W := b0::T488
def T700 : List W := b0::T492
def T701 : List W := b0::T494
def T702 : List W := b0::T499
def T703 : List W := b0::T500
def T704 : List W := b0::T502
def T705 : List W := b0::T504
def T706 : List W := b0::T506
def T707 : List W := b0::T507
def T708 : List W := b0::T508
def T709 : List W := b0::T515
def T710 : List W := b0::T517
def T711 : List W := b0::T518
def T712 : List W := b0::T522
def T713 : List W := b0::T528
def T714 : List W := b0::T534
def T715 : List W := b0::T542
def T716 : List W := b0::T553
def T717 : List W := b0::T572
def T718 : List W := b0::T591
def T719 : List W := b0::T592
def T720 : List W := h19::T436
def T721 : List W := d19::T436
def T722 : List W := v18::T436
def T723 : List W := v19::T436
def T724 : List W := s2::T436
def T725 : List W := y1::T436
def T726 : List W := z19::T436
def T727 : List W := v0::T436
def T728 : List W := r0::T436
def T729 : List W := t0::T436
def T730 : List W := f23::T465
def T731 : List W := s24::T436
def T732 : List W := j9::T436
def T733 : List W := z0::T436
def T734 : List W := i4::T436
def T735 : List W := c0::T503
def T736 : List W := c0::T509
def T737 : List W := c0::T510
def T738 : List W := c0::T511
def T739 : List W := c0::T512
def T740 : List W := c0::T513
def T741 : List W := c0::T514
def T742 : List W := c0::T518
def T743 : List W := c0::T519
def T744 : List W := c0::T524
def T745 : List W := c0::T525
def T746 : List W := c0::T526
def T747 : List W := c0::T530
def T748 : List W := c0::T531
def T749 : List W := c0::T533
def T750 : List W := c0::T535
def T751 : List W := c0::d0::a33::T123
def T752 : List W := c0::T537
def T753 : List W := c0::T538
def T754 : List W := c0::T539
def T755 : List W := c0::d0::e0::T130
def T756 : List W := c0::T540
def T757 : List W := [c0,d0,e0,m0,g0,p33]
def T758 : List W := c0::T543
def T759 : List W := c0::T544
def T760 : List W := c0::T545
def T761 : List W := c0::T546
def T762 : List W := c0::T548
def T763 : List W := c0::T549
def T764 : List W := c0::d0::e0::a10::T0
def T765 : List W := c0::T552
def T766 : List W := c0::T555
def T767 : List W := c0::T556
def T768 : List W := c0::T559
def T769 : List W := [c0,d0,e0,g0,n35,f0]
def T770 : List W := c0::T560
def T771 : List W := c0::T561
def T772 : List W := c0::T562
def T773 : List W := c0::T563
def T774 : List W := c0::T564
def T775 : List W := c0::T568
def T776 : List W := c0::T569
def T777 : List W := c0::T570
def T778 : List W := c0::T571
def T779 : List W := c0::T572
def T780 : List W := c0::T577
def T781 : List W := c0::T578
def T782 : List W := c0::T580
def T783 : List W := c0::T581
def T784 : List W := c0::T583
def T785 : List W := c0::T584
def T786 : List W := c0::T585
def T787 : List W := c0::T587
def T788 : List W := c0::T594
def T789 : List W := c0::T595
def T790 : List W := c0::T598
def T791 : List W := c0::d0::T383
def T792 : List W := c0::T599
def T793 : List W := c0::T600
def T794 : List W := h24::T540
def T795 : List W := d0::T602
def T796 : List W := d0::T612
def T797 : List W := d0::T616
def T798 : List W := d0::T621
def T799 : List W := d0::T629
def T800 : List W := d0::e0::g0::g34::T46
def T801 : List W := d0::T633
abbrev CT := BinaryTree (Nat × List (List W))
def S4_0 : CT := (.node (67,[p0::T288]) (.node (56,[c0::m0::s26::T0]) (.node (40,[r3::T388]) (.node (37,[[d0,e0,g0,q0,g32],b0::e0::s26::T10]) .nil .nil) (.node (43,[d0::e0::m0::T9]) .nil .nil)) (.node (60,[d0::y5::T132,h1::T288]) (.node (59,[c0::h5::T146]) .nil .nil) (.node (65,[T427,[j0,e0,g0,i6,o3]]) .nil .nil))) (.node (115,[m0::a1::T216]) (.node (85,[[d0,e0,w0,m7,u2]]) (.node (71,[[a1,g0,w0,c1,u2]]) .nil .nil) (.node (99,[m0::u4::T153]) .nil .nil)) (.node (148,[x0::T380]) (.node (139,[d0::m0::T136]) .nil .nil) .nil)))
def S4_1 : CT := (.node (230,[m0::T395]) (.node (184,[b0::e0::a1::T9]) (.node (165,[T614]) (.node (158,[p0::T387]) .nil .nil) (.node (177,[l2::T370]) .nil .nil)) (.node (208,[[j0,c0,e0,g0,u32]]) (.node (196,[d0::f1::a28::T10,j0::T275]) .nil .nil) (.node (229,[j2::T380]) .nil .nil))) (.node (282,[h5::T408]) (.node (267,[d0::e0::v36::T46]) (.node (254,[d0::y5::g0::T79]) .nil .nil) (.node (269,[f2::T380]) .nil .nil)) (.node (287,[j0::T331]) (.node (285,[c0::n29::T171]) .nil .nil) .nil)))
def R4_0 : CT := .node (151,[h1::T387]) S4_0 S4_1
def S4_2 : CT := (.node (337,[s19::T331]) (.node (312,[c0::y4::T123]) (.node (295,[T435]) (.node (292,[d0::m0::T176,k25::T353]) .nil .nil) (.node (310,[[c0,m0,g0,f0,f27]]) .nil .nil)) (.node (334,[h1::T380]) (.node (330,[T536,a0::T288]) .nil .nil) (.node (336,[[j0,e0,g0,c1,c17]]) .nil .nil))) (.node (369,[[m0,g0,w0,c1,a5]]) (.node (341,[p0::T380]) (.node (339,[c0::n29::T195]) .nil .nil) (.node (348,[j0::T259]) .nil .nil)) (.node (388,[d0::f1::T134]) (.node (383,[[c0,d0,m0,g0,x32]]) .nil .nil) .nil)))
def S4_3 : CT := (.node (470,[d0::m0::T241]) (.node (415,[r0::c0::T150]) (.node (409,[d0::T401]) (.node (408,[d0::m0::T214]) .nil .nil) (.node (412,[c0::T293]) .nil .nil)) (.node (460,[l2::T259]) (.node (421,[a0::T387]) .nil .nil) .nil)) (.node (538,[c0::T288]) (.node (515,[d0::u5::T132]) (.node (479,[T611]) .nil .nil) (.node (517,[c0::m4::T89]) .nil .nil)) (.node (570,[b0::d0::u29::T10]) (.node (565,[T428]) .nil .nil) .nil)))
def R4_1 : CT := .node (398,[c0::k25::T150]) S4_2 S4_3
def R4_2 : CT := .node (291,[[b0,e0,g0,w0,f27]]) R4_0 R4_1
def S4_4 : CT := (.node (629,[c0::T387]) (.node (615,[c0::s4::T123]) (.node (592,[d0::e0::b12::T10]) (.node (584,[T470]) .nil .nil) (.node (595,[c0::d0::u30::T0]) .nil .nil)) (.node (624,[[d0,e0,g0,f0,z36]]) (.node (622,[l1::T380]) .nil .nil) (.node (626,[d1::T387]) .nil .nil))) (.node (656,[T429]) (.node (637,[c0::m28::T195]) (.node (632,[d0::T387]) .nil .nil) (.node (645,[m4::T370]) .nil .nil)) (.node (675,[T497]) (.node (672,[T642]) .nil .nil) .nil)))
def S4_5 : CT := (.node (733,[c0::m0::T148]) (.node (707,[d0::m28::T189]) (.node (698,[i4::T370]) (.node (687,[j0::T380,c0::d0::h5::T2]) .nil .nil) (.node (704,[v1::T275]) .nil .nil)) (.node (714,[b0::e0::u4::T76]) (.node (710,[T468]) .nil .nil) (.node (717,[b0::T259]) .nil .nil))) (.node (752,[c0::b12::T151]) (.node (745,[d0::m0::p6::T10]) (.node (735,[d0::f1::T124]) .nil .nil) (.node (751,[d0::a33::T124,r3::d1::T130]) .nil .nil)) (.node (780,[d0::h5::a37::T0]) (.node (757,[r3::T285]) .nil .nil) .nil)))
def R4_3 : CT := .node (681,[c0::a33::h5::T12]) S4_4 S4_5
def S4_6 : CT := (.node (858,[T496]) (.node (812,[c0::T380]) (.node (795,[v1::T331]) (.node (794,[d0::t30::T189]) .nil .nil) (.node (808,[r3::T243]) .nil .nil)) (.node (839,[d2::T370]) (.node (815,[d0::T380]) .nil .nil) (.node (855,[T641]) .nil .nil))) (.node (893,[[c0,d0,g0,f0,v30]]) (.node (874,[x0::m4::T89]) (.node (873,[b0::T387]) .nil .nil) (.node (883,[m4::T372]) .nil .nil)) (.node (898,[T646]) (.node (895,[x0::T288]) .nil .nil) .nil)))
def S4_7 : CT := (.node (964,[n9::T370]) (.node (931,[T465,r0::T312]) (.node (928,[T597]) (.node (924,[d0::e0::o2::T76]) .nil .nil) (.node (930,[j0::y36::T85]) .nil .nil)) (.node (955,[j0::T311]) (.node (940,[[h5,g0,w0,c1,o3]]) .nil .nil) .nil)) (.node (1003,[T618]) (.node (978,[r3::T282]) (.node (972,[x0::s4::T123,r0::d7::T123,r3::d1::T123]) .nil .nil) (.node (989,[c0::d0::h5::T56]) .nil .nil)) (.node (1015,[e0::o2::T147]) (.node (1005,[[c0,d0,h5,f0,b37]]) .nil .nil) .nil)))
def R4_4 : CT := .node (912,[d0::e0::T134]) S4_6 S4_7
def R4_5 : CT := .node (782,[b0::T288]) R4_3 R4_4
def R4_6 : CT := .node (581,[d0::m0::T234]) R4_2 R4_5
def S5_0 : CT := (.node (6,[h0::T429]) (.node (2,[[b0,d0,e0,g0,w0,k15],c0::d0::T380]) (.node (1,[i4::T572,z0::T597,u18::T436,m21::T428]) (.node (0,[T740]) .nil .nil) .nil) (.node (4,[T734,z0::T465]) .nil .nil)) (.node (15,[z35::T465,b0::T470]) (.node (12,[z35::T597]) (.node (8,[d0::f1::m0::T153,b0::T579]) .nil .nil) .nil) (.node (17,[j0::T444,j0::T502]) .nil .nil)))
def S5_1 : CT := (.node (29,[n2::T536]) (.node (26,[n9::T440,a20::T495,n9::T427]) (.node (25,[i4::T536,h0::T497]) (.node (23,[d0::h5::T215,n9::q4::T370]) .nil .nil) .nil) (.node (27,[j0::e0::j1::T213,j0::T494]) .nil .nil)) (.node (34,[f1::e0::u4::T165]) (.node (32,[[b0,d0,e0,g0,w0,l17]]) (.node (31,[[c0,d0,e0,g0,t31,u2],d0::e0::m0::T241]) .nil .nil) .nil) (.node (35,[b0::T380]) .nil .nil)))
def R5_7 : CT := .node (20,[m21::T470]) S5_0 S5_1
def S5_2 : CT := (.node (44,[c0::d0::y5::m0::T6]) (.node (42,[j0::e0::h7::T213,c0::T641,c0::d1::T379,h1::c0::y4::T123,c0::s0::T379]) (.node (40,[r3::T388,f1::T618]) (.node (37,[[d0,e0,g0,q0,g32],[c0,d0,e0,g0,i6,u2],b0::e0::s26::T10]) .nil .nil) .nil) (.node (43,[d0::e0::m0::T9]) .nil .nil)) (.node (48,[c0::d0::T379]) (.node (47,[d0::e0::g0::t6::T79,b0::t3::T275]) (.node (45,[d0::T641]) .nil .nil) .nil) (.node (49,[[c0,d0,h5,g0,f0,c10]]) .nil .nil)))
def S5_3 : CT := (.node (58,[l2::T603]) (.node (56,[j0::T471]) (.node (54,[c0::m4::T293]) (.node (52,[f1::e0::o2::T147]) .nil .nil) .nil) (.node (57,[j0::T451]) .nil .nil)) (.node (60,[d0::y5::T132,h1::T536]) (.node (59,[c0::h5::T146]) .nil .nil) (.node (63,[[d0,h5,g0,f0,w0,z9]]) .nil .nil)))
def R5_8 : CT := .node (51,[[d0,f1,m0,g0,y0,w0],r0::T496,m4::d0::T401]) S5_2 S5_3
def R5_9 : CT := .node (36,[T662]) R5_7 R5_8
def S5_4 : CT := (.node (73,[j0::T528,c0::k25::T324,T693]) (.node (71,[[c0,d0,h5,g0,r9,f0]]) (.node (67,[p0::T536,c0::k25::T340,T726,b0::c0::T291,d0::a28::T404]) (.node (66,[c0::d0::h5::T205,t3::T470]) .nil .nil) .nil) (.node (72,[d2::T495,[b0,d0,e0,g0,g32,e5]]) .nil .nil)) (.node (76,[j0::c0::s4::T85,d0::f1::f6::T132]) (.node (75,[[j0,c0,e0,g0,i6,c1]]) (.node (74,[n9::T534,m0::a1::T415,b0::d0::f1::f5::T10]) .nil .nil) .nil) (.node (77,[c0::T643]) .nil .nil)))
def S5_5 : CT := (.node (84,[T798,d0::f1::m0::g0::T69]) (.node (81,[T767]) (.node (80,[c0::d0::h5::T207]) (.node (79,[T708]) .nil .nil) .nil) (.node (83,[l1::T427]) .nil .nil)) (.node (87,[T756,i4::c0::T334]) (.node (85,[d0::f1::e0::g0::T79,c0::T646]) .nil .nil) (.node (88,[d0::T646]) .nil .nil)))
def R5_10 : CT := .node (78,[T801]) S5_4 S5_5
def S5_6 : CT := (.node (106,[b0::T497,w19::T483]) (.node (99,[T754,d0::e0::m0::T212,a20::T436,v1::T517]) (.node (98,[t1::T465]) (.node (93,[d0::f1::m0::u3::T10]) .nil .nil) .nil) (.node (102,[[r0,d0,e0,g0,q0,m6],d0::f1::m0::T165]) .nil .nil)) (.node (113,[c0::d0::e0::w6::T57]) (.node (112,[d1::T597,b0::T628,d0::s0::T378]) (.node (109,[h3::T465,x0::T428]) .nil .nil) .nil) (.node (114,[T659,j0::T490,T732]) .nil .nil)))
def S5_7 : CT := (.node (121,[r0::T597,j0::c0::v5::T171,[d0,e0,g0,q0,e1,g32]]) (.node (118,[r0::c0::d1::T123]) (.node (117,[c0::f1::h5::T146]) (.node (116,[c0::m4::T367]) .nil .nil) .nil) (.node (120,[d0::f1::o2::T132]) .nil .nil)) (.node (123,[j0::f1::T370]) (.node (122,[j0::T447]) .nil .nil) (.node (124,[r0::T465,k2::T534]) .nil .nil)))
def R5_11 : CT := .node (115,[c0::d1::T282,c0::T597,c0::d0::T312,T683,T738]) S5_6 S5_7
def R5_12 : CT := .node (89,[T705,T670]) R5_10 R5_11
def R5_13 : CT := .node (65,[T427,c0::d0::f1::T154,c0::d0::m28::T209]) R5_9 R5_12
def S5_8 : CT := (.node (134,[r3::T540]) (.node (131,[c0::T645,j0::c0::z4::T85,c0::d0::o1::T123]) (.node (130,[d0::h5::T396]) (.node (128,[r3::T556,m0::a1::T421,x0::T470]) .nil .nil) .nil) (.node (133,[c0::d0::h5::T138]) .nil .nil)) (.node (138,[b0::t3::T331]) (.node (137,[c0::d0::v5::T206]) (.node (135,[x36::T465]) .nil .nil) .nil) (.node (139,[d0::f1::T384,c0::d0::e0::q0::T56,x0::c0::d0::u30::T0]) .nil .nil)))
def S5_9 : CT := (.node (151,[b0::c0::d0::h29::T0,n9::c0::T370]) (.node (149,[j0::T637]) (.node (148,[j0::T440]) (.node (145,[T655,c0::d0::e0::T133,l0::T465,j0::T588,[b0,d0,y5,e0,g0,e17]]) .nil .nil) .nil) (.node (150,[[b0,d0,f1,e0,g0,z13]]) .nil .nil)) (.node (156,[c0::d7::T282]) (.node (154,[n9::T591]) (.node (153,[c0::d0::w36::T85]) .nil .nil) .nil) (.node (157,[c0::d0::e0::o2::T56,t3::T497]) .nil .nil)))
def R5_14 : CT := .node (142,[T695,d2::T572,j0::c0::d1::T89]) S5_8 S5_9
def S5_10 : CT := (.node (169,[r3::T604]) (.node (164,[v0::T465]) (.node (161,[v0::T597]) (.node (159,[T694,j0::z0::T370]) .nil .nil) .nil) (.node (165,[T614,[d0,e0,g0,w0,c1,u2]]) .nil .nil)) (.node (176,[c0::d0::h5::T188]) (.node (173,[T716]) (.node (171,[b0::T521]) .nil .nil) .nil) (.node (177,[l2::T370,c2::T534]) .nil .nil)))
def S5_11 : CT := (.node (187,[j0::q5::T370]) (.node (184,[b0::e0::a1::T9,c0::d0::T400]) (.node (183,[c0::z2::T282]) (.node (181,[w9::T465]) .nil .nil) .nil) (.node (185,[e12::T436,T667]) .nil .nil)) (.node (190,[T736]) (.node (188,[j0::T479]) .nil .nil) (.node (191,[c0::d0::h5::T180]) .nil .nil)))
def R5_15 : CT := .node (179,[i4::c0::l34::T85]) S5_10 S5_11
def R5_16 : CT := .node (158,[j0::d0::e0::T176]) R5_14 R5_15
def S5_12 : CT := (.node (200,[d0::e0::T394,x0::T541,x0::T429]) (.node (197,[[j0,c0,e0,g0,q6,c1],d0::f1::m0::T136,n9::T495]) (.node (196,[j0::T534,d0::f1::a28::T10,j0::T275]) (.node (194,[x0::T557,n9::T638]) .nil .nil) .nil) (.node (199,[c0::i0::T282]) .nil .nil)) (.node (203,[d0::e0::g0::q0::T81]) (.node (202,[c0::d0::f1::T141]) (.node (201,[d0::T644,t27::T572,d0::m0::g0::t6::T78,k25::e0::T423]) .nil .nil) .nil) (.node (204,[T792,c0::k25::T363,c0::d0::h5::T155,c0::h5::g0::f0::T82]) .nil .nil)))
def S5_13 : CT := (.node (214,[z6::T536]) (.node (209,[d0::e0::m0::T216]) (.node (208,[[j0,c0,e0,g0,u32]]) (.node (207,[r0::T498]) .nil .nil) .nil) (.node (213,[[c0,h5,g0,f0,c1,e5],d0::h5::T425]) .nil .nil)) (.node (219,[x0::T497]) (.node (216,[c0::d0::h5::T208]) .nil .nil) (.node (230,[c0::T624]) .nil .nil)))
def R5_17 : CT := .node (205,[c0::d0::h5::T181,d0::e0::o2::T147]) S5_12 S5_13
def S5_14 : CT := (.node (239,[t4::T536,d0::f1::m0::g0::T78]) (.node (236,[c0::T617]) (.node (235,[c0::d0::h5::T156]) (.node (234,[c0::b1::T282]) .nil .nil) .nil) (.node (237,[b5::T465]) .nil .nil)) (.node (242,[j0::T506]) (.node (241,[z6::c0::d0::m0::T59,T790]) (.node (240,[d0::f1::m0::s1::T10,r3::k2::T344]) .nil .nil) .nil) (.node (243,[b0::T454,[c0,d0,g0,f0,x5,u2]]) .nil .nil)))
def S5_15 : CT := (.node (253,[b0::d0::f1::j5::T10,b0::d0::e0::f6::T10]) (.node (248,[j0::T473,j0::T614,c0::T615,c0::d0::e0::h5::T2]) (.node (247,[b0::i22::T245]) (.node (246,[c0::d0::h5::T199]) .nil .nil) .nil) (.node (251,[r3::T599,c0::d0::h5::T174]) .nil .nil)) (.node (258,[j0::T522]) (.node (254,[j0::d0::f1::T115]) .nil .nil) (.node (259,[x4::T465]) .nil .nil)))
def R5_18 : CT := .node (244,[[d0,e0,w0,m7,y14]]) S5_14 S5_15
def R5_19 : CT := .node (231,[b1::T597]) R5_17 R5_18
def R5_20 : CT := .node (193,[c0::d0::h5::T187,d0::T618]) R5_16 R5_19
def R5_21 : CT := .node (127,[[d0,e0,m0,g0,e1,g32]]) R5_13 R5_20
def S5_16 : CT := (.node (270,[n9::T436,c0::d0::h5::T185,j0::T450,j0::d1::T370,q1::T534,j0::s0::T370,c0::d0::h5::T146]) (.node (267,[n9::T572,c0::k25::T364]) (.node (265,[d0::q3::T320]) (.node (264,[T757,n2::T428,T682,T722]) .nil .nil) .nil) (.node (268,[T721]) .nil .nil)) (.node (274,[d0::h5::g0::T235]) (.node (273,[j0::c0::T370]) (.node (271,[T755]) .nil .nil) .nil) (.node (275,[b0::r3::T332,b0::a23::T245]) .nil .nil)))
def S5_17 : CT := (.node (283,[n2::T470]) (.node (279,[T772,j0::r0::T370]) (.node (278,[d0::e0::T424,b0::T501]) (.node (277,[c0::d0::h5::T201]) .nil .nil) .nil) (.node (281,[T785,h0::T465,[c0,d0,h5,g0,f0,w30]]) .nil .nil)) (.node (287,[j0::T331]) (.node (286,[c0::d0::h5::T209,b0::d0::e0::h7::T2]) (.node (285,[c0::n29::T171]) .nil .nil) .nil) (.node (288,[f1::m0::T395]) .nil .nil)))
def R5_22 : CT := .node (276,[j0::T591]) S5_16 S5_17
def S5_18 : CT := (.node (296,[d0::f1::e0::T124]) (.node (292,[d0::m0::T176,d0::f1::m0::j1::T10,k25::T353,[r3,d0,e0,g0,q0,g32]]) (.node (291,[b0::c0::e0::s26::T0,c0::d0::c33::T131,[b0,e0,g0,w0,f27]]) (.node (290,[T678]) .nil .nil) .nil) (.node (295,[T435,b0::d0::y5::T100,h1::T428]) .nil .nil)) (.node (303,[q11::T465]) (.node (302,[d0::f1::m0::g0::T79,p0::T428]) (.node (300,[j0::l0::T370]) .nil .nil) .nil) (.node (307,[d0::f1::m0::h7::T10]) .nil .nil)))
def S5_19 : CT := (.node (316,[T715,j0::T638,T720]) (.node (314,[c0::d0::y5::T131,h1::T470,[c0,h5,g0,f0,c1,w4]]) (.node (312,[c0::y4::T123]) (.node (311,[x0::r0::T243,[b0,e0,g0,t6,w0,f27],d0::y5::T390]) .nil .nil) .nil) (.node (315,[n0::T597]) .nil .nil)) (.node (318,[n0::T465]) (.node (317,[d0::m0::a1::T215]) .nil .nil) (.node (319,[T650,j0::v0::T370,[d0,m0,g0,w0,c1,i1]]) .nil .nil)))
def R5_23 : CT := .node (308,[j0::u5::T370,l2::T534]) S5_18 S5_19
def R5_24 : CT := .node (289,[b0::T496]) R5_22 R5_23
def S5_20 : CT := (.node (330,[T536,T288,a0::T536,[c0,m0,g0,t6,f0,f27]]) (.node (328,[r3::T584]) (.node (325,[d0::h5::T211,[c0,a1,g0,f0,c1,u2]]) (.node (321,[p0::T470]) .nil .nil) .nil) (.node (329,[x1::T465,b0::T646]) .nil .nil)) (.node (336,[j0::d0::e0::T241]) (.node (335,[j0::T500]) (.node (334,[b0::e0::u4::T153,[c0,d0,f1,m0,g0,t31]]) .nil .nil) .nil) (.node (337,[s19::T331]) .nil .nil)))
def S5_21 : CT := (.node (345,[j0::T610]) (.node (343,[b0::T573,b0::d0::e0::T134]) (.node (342,[c0::d0::e0::T186]) (.node (341,[x0::b0::e0::T152]) .nil .nil) .nil) (.node (344,[T666]) .nil .nil)) (.node (350,[b0::e0::a1::T216,b0::r4::T89]) (.node (348,[j0::T259]) .nil .nil) (.node (353,[c0::m0::u4::T151,b0::d0::y5::T115]) .nil .nil)))
def R5_25 : CT := .node (339,[[c0,d0,e0,f0,m7,u2],c0::n29::T195]) S5_20 S5_21
def S5_22 : CT := (.node (369,[c0::m0::a1::T209]) (.node (362,[T684]) (.node (359,[b0::T597]) (.node (355,[n2::T429,d0::e0::m0::T198]) .nil .nil) .nil) (.node (368,[T663,l3::T465]) .nil .nil)) (.node (373,[T741,c0::T614]) (.node (372,[c0::d0::y5::T133,b0::d0::b30::T100]) (.node (371,[[j0,e0,g0,w0,c1,e4]]) .nil .nil) .nil) (.node (374,[b0::d0::e0::T136,n2::T497,[j0,c0,e0,g0,c1,e4]]) .nil .nil)))
def S5_23 : CT := (.node (387,[c0::d0::h5::T197]) (.node (384,[c0::d0::n29::T206]) (.node (383,[c0::d0::h5::T143]) (.node (379,[T769]) .nil .nil) .nil) (.node (386,[h1::T429,T668,T704]) .nil .nil)) (.node (389,[T651,b2::T597,j0::b1::T370]) (.node (388,[d0::f1::T134]) .nil .nil) (.node (392,[T648,b2::T465,j0::T431,[c0,e0,g0,f0,c1,z9]]) .nil .nil)))
def R5_26 : CT := .node (376,[d0::T614]) S5_22 S5_23
def R5_27 : CT := .node (354,[j0::T475,T764]) R5_25 R5_26
def R5_28 : CT := .node (320,[T746]) R5_24 R5_27
def S5_24 : CT := (.node (400,[i4::c0::j7::T85]) (.node (396,[T701,[d0,f1,m0,g0,w0,w1]]) (.node (395,[d0::a1::T424,n9::b0::T370,s19::T610]) (.node (394,[[d0,e0,g0,w0,k1,u2],T691,c0::d0::h5::T173]) .nil .nil) .nil) (.node (398,[c0::d0::T407,c0::k25::T150]) .nil .nil)) (.node (404,[j0::d0::e0::h7::T77,j0::T590]) (.node (402,[x0::T496,c0::d0::t9::T123]) (.node (401,[[j0,e0,g0,w0,c1,o3],r0::c0::T407]) .nil .nil) .nil) (.node (405,[h1::T497]) .nil .nil)))
def S5_25 : CT := (.node (412,[c0::T293,p0::T497]) (.node (409,[d0::T401,l19::T436]) (.node (408,[d0::m0::T214,j0::T461]) (.node (407,[j0::T448,T709]) .nil .nil) .nil) (.node (410,[q4::T536,j0::T452]) .nil .nil)) (.node (415,[r0::c0::T150,[b0,d0,f1,e0,g0,e17]]) (.node (414,[[d0,f1,m0,g0,e1,w0]]) (.node (413,[j0::T536,t3::T465]) .nil .nil) .nil) (.node (416,[e0::T641]) .nil .nil)))
def R5_29 : CT := .node (406,[c3::T536]) S5_24 S5_25
def S5_26 : CT := (.node (426,[T674]) (.node (424,[z0::T536]) (.node (422,[j0::T445]) (.node (421,[T387]) .nil .nil) .nil) (.node (425,[T688]) .nil .nil)) (.node (431,[l2::T495,b0::r0::T289]) (.node (430,[c0::e0::u4::T206]) (.node (427,[d0::y5::T394]) .nil .nil) .nil) (.node (432,[d0::T647,j0::e0::g0::w0::T82]) .nil .nil)))
def S5_27 : CT := (.node (440,[[c0,d0,e0,g0,f0,y14]]) (.node (438,[y18::T436]) (.node (435,[T793,j0::c0::T373,c0::d0::l5::T206,c0::d0::m0::j1::T83]) (.node (434,[p3::T465,b0::T618,y3::T535]) .nil .nil) .nil) (.node (439,[j0::T432]) .nil .nil)) (.node (442,[T713,s19::T436]) (.node (441,[[j0,e0,g0,w0,c1,e5]]) .nil .nil) (.node (443,[d0::h5::T409]) .nil .nil)))
def R5_30 : CT := .node (433,[j0::T486,j0::x0::s4::T85,j0::r0::d7::T85,j0::r3::T242]) S5_26 S5_27
def R5_31 : CT := .node (419,[c0::T613,o21::T572]) R5_29 R5_30
def S5_28 : CT := (.node (453,[e0::a1::T414]) (.node (450,[j0::T457,m3::T535]) (.node (447,[p0::T468]) (.node (446,[c0::d0::h5::T163]) .nil .nil) .nil) (.node (452,[d0::f1::q5::T132]) .nil .nil)) (.node (462,[[d0,e0,g0,f0,w0,z9]]) (.node (460,[b4::T465,l2::T259,T676]) (.node (459,[e0::T646]) .nil .nil) .nil) (.node (465,[c0::d0::e0::T205,b0::T623]) .nil .nil)))
def S5_29 : CT := (.node (474,[[b0,d0,e0,w0,m7,i1],b0::t4::T275,t0::T597]) (.node (472,[x0::T597]) (.node (470,[d0::m0::T241,i25::T436,c0::d0::f1::T150]) (.node (468,[d0::f1::T393,T696,T685,z6::T470]) .nil .nil) .nil) (.node (473,[j0::n0::T370]) .nil .nil)) (.node (477,[t0::T465]) (.node (475,[x0::T465]) .nil .nil) (.node (479,[T611]) .nil .nil)))
def R5_32 : CT := .node (466,[T739,d0::f1::m0::T214]) S5_28 S5_29
def S5_30 : CT := (.node (489,[T796,b0::d0::y36::T85]) (.node (485,[k19::T436]) (.node (483,[j2::T496]) (.node (482,[c0::h5::T403]) .nil .nil) .nil) (.node (486,[h2::T628]) .nil .nil)) (.node (492,[T752]) (.node (491,[T671]) (.node (490,[c0::d0::k0::T123]) .nil .nil) .nil) (.node (493,[t4::T470,[c0,d0,m0,f0,m7,i1]]) .nil .nil)))
def S5_31 : CT := (.node (505,[j0::T592,j0::x0::T249]) (.node (501,[l2::T572]) (.node (500,[c0::d1::T244]) (.node (498,[[c0,d0,e0,f0,m7,y14]]) .nil .nil) .nil) (.node (504,[T653,j0::T485]) .nil .nil)) (.node (508,[c0::d0::y5::T206]) (.node (506,[c0::k25::T245,[c0,h5,g0,f0,c6,c1]]) .nil .nil) (.node (510,[s27::T572]) .nil .nil)))
def R5_33 : CT := .node (494,[T707]) S5_30 S5_31
def R5_34 : CT := .node (481,[x0::r0::T282,q18::T436]) R5_32 R5_33
def R5_35 : CT := .node (445,[c0::d0::T399,b0::d0::d30::T100]) R5_31 R5_34
def R5_36 : CT := .node (393,[p0::T429]) R5_28 R5_35
def R5_37 : CT := .node (261,[x0::b0::T259]) R5_21 R5_36
def S5_32 : CT := (.node (519,[c20::T436]) (.node (517,[T664,j0::b0::T370,c0::m4::T89,c0::j7::T282,i4::d0::e0::f6::T10]) (.node (515,[d0::u5::T132]) (.node (514,[b0::q4::T370,j0::T593,r2::T465,b0::d0::T311,b0::T588]) .nil .nil) .nil) (.node (518,[e0::g0::w6::T74,b0::T637]) .nil .nil)) (.node (535,[d1::T536,d0::s0::T321,d0::f1::v11::T132]) (.node (527,[b0::d0::e0::T176,b0::d0::e0::j1::T76]) (.node (523,[f2::T496]) .nil .nil) .nil) (.node (536,[c0::h5::T405]) .nil .nil)))
def S5_33 : CT := (.node (545,[l2::r3::T242,[b0,c0,e0,g0,f0,f27]]) (.node (543,[d0::m0::g0::t6::T46]) (.node (542,[[j0,e0,g0,w0,c1,w4],b0::d0::e0::h7::T76]) (.node (541,[j0::T492]) .nil .nil) .nil) (.node (544,[r0::T536,d0::f1::h5::T135]) .nil .nil)) (.node (548,[d0::m0::g0::T241]) (.node (547,[b2::T427]) (.node (546,[c0::d0::m0::T175,c0::d0::m0::j1::T56,j0::T467]) .nil .nil) .nil) (.node (549,[n1::T534]) .nil .nil)))
def R5_38 : CT := .node (538,[c0::T536,c0::T288]) S5_32 S5_33
def S5_34 : CT := (.node (561,[c0::d0::h5::T139]) (.node (558,[d0::h5::l9::T189]) (.node (556,[j2::T465,[c0,d0,m0,f0,m7,u2]]) (.node (553,[j2::T597,d0::f1::m0::u0::T10]) .nil .nil) .nil) (.node (559,[z6::T497]) .nil .nil)) (.node (568,[b0::T439]) (.node (565,[T714,T428,l0::T536,a0::T428,b0::t4::T331,[b0,q4,f1,e0,g0,o3]]) (.node (564,[x0::r0::T388]) .nil .nil) .nil) (.node (570,[b0::d0::u29::T10]) .nil .nil)))
def S5_35 : CT := (.node (584,[T750,T470,v0::T536,a0::T470,t4::T497,i4::c0::f1::T155]) (.node (580,[s9::T465]) (.node (579,[c0::d0::h5::T179,c0::h5::g0::y0::T51]) (.node (576,[d0::h5::g0::f0::T67]) .nil .nil) .nil) (.node (581,[d0::f1::T390,d0::m0::T234]) .nil .nil)) (.node (586,[j0::T462,d0::e0::d12::T189]) (.node (585,[b0::d0::e0::t6::T76]) .nil .nil) (.node (588,[h1::T496]) .nil .nil)))
def R5_39 : CT := .node (575,[c0::d0::h5::T193]) S5_34 S5_35
def R5_40 : CT := .node (551,[l2::T432]) R5_38 R5_39
def S5_36 : CT := (.node (595,[c0::d0::u30::T0,p0::T496]) (.node (592,[d0::e0::b12::T10]) (.node (591,[s19::T492]) (.node (590,[j0::d0::r5::T169]) .nil .nil) .nil) (.node (593,[f2::T597]) .nil .nil)) (.node (601,[j0::e0::g0::w6::T74]) (.node (600,[d0::e0::f6::T132,c0::d0::a33::T131]) (.node (596,[f2::T465,c0::d0::f1::T134]) .nil .nil) .nil) (.node (604,[T380,[b0,e0,g0,w0,c1,a5],c0::d0::m0::t6::T56]) .nil .nil)))
def S5_37 : CT := (.node (612,[j0::T517,b0::o24::T275,r0::c0::T375,d0::q3::T123]) (.node (609,[T789]) (.node (608,[b0::T575]) (.node (606,[d0::h5::T404,b0::r4::T319]) .nil .nil) .nil) (.node (611,[T706]) .nil .nil)) (.node (616,[l2::T485,r3::e0::T402]) (.node (615,[c0::s4::T123]) .nil .nil) (.node (617,[T689,c0::d1::T293,c0::d0::T401]) .nil .nil)))
def R5_41 : CT := .node (605,[d0::e0::h5::T215,d0::f1::t9::T100]) S5_36 S5_37
def S5_38 : CT := (.node (626,[i4::T465,l2::T593]) (.node (624,[d0::f1::m0::e2::T10]) (.node (623,[b0::d0::f1::T115,[c0,m0,g0,f0,c1,a5],i4::T597]) (.node (622,[r3::T619]) .nil .nil) .nil) (.node (625,[c0::r4::T320,d0::f1::m0::g0::T68]) .nil .nil)) (.node (630,[j0::x0::T370,n2::T465]) (.node (629,[c0::T387]) (.node (627,[T712,c19::T436]) .nil .nil) .nil) (.node (631,[r3::T535,o24::T470]) .nil .nil)))
def S5_39 : CT := (.node (638,[v2::T465]) (.node (636,[T774,d0::f1::m0::g0::T80,c0::h5::T391]) (.node (634,[c12::T465,h1::c0::d0::T205]) (.node (633,[b0::e0::u4::h7::T10]) .nil .nil) .nil) (.node (637,[c0::m0::u4::T157,c0::m28::T195]) .nil .nil)) (.node (641,[T692,T665]) (.node (639,[T673,d0::f1::m0::T234]) .nil .nil) (.node (642,[c0::d0::f1::T133,d0::y5::T325]) .nil .nil)))
def R5_42 : CT := .node (632,[d0::T387,j0::t0::T370]) S5_38 S5_39
def R5_43 : CT := .node (618,[[b0,c0,d0,e0,g0,x32],b0::e0::u4::j1::T10]) R5_41 R5_42
def R5_44 : CT := .node (589,[c0::T547]) R5_40 R5_43
def S5_40 : CT := (.node (649,[b0::d0::e0::e1::T76,d0::h5::g0::T224]) (.node (647,[c0::m0::u4::T206]) (.node (646,[s12::T465]) (.node (645,[T718,m4::T370,d0::q5::T390,[b0,d0,e0,g0,i6,o3]]) .nil .nil) .nil) (.node (648,[j0::T428,[c0,d0,f1,m0,g0,k6],c0::d0::q5::T131]) .nil .nil)) (.node (654,[b1::T536]) (.node (653,[s7::T465]) (.node (652,[c0::T596,e25::T436]) .nil .nil) .nil) (.node (656,[T429,a0::T429]) .nil .nil)))
def S5_41 : CT := (.node (665,[p0::T597]) (.node (661,[h1::T465]) (.node (660,[j0::T579]) (.node (659,[d0::m0::g0::T234]) .nil .nil) .nil) (.node (662,[c0::d0::m0::T200]) .nil .nil)) (.node (670,[b0::c0::T271,b0::q4::e0::g35::T0]) (.node (668,[p0::T465,c0::d0::m0::e1::T56]) (.node (666,[d0::f1::m0::g0::T75]) .nil .nil) .nil) (.node (671,[T730]) .nil .nil)))
def R5_45 : CT := .node (658,[h1::T597]) S5_40 S5_41
def S5_42 : CT := (.node (681,[c0::a33::h5::T12]) (.node (677,[c0::d0::h5::T125,b0::l4::T319]) (.node (676,[b0::d0::e0::d17::T0]) (.node (675,[T497,a0::T497]) .nil .nil) .nil) (.node (679,[b0::q27::T275]) .nil .nil)) (.node (687,[c0::d0::h5::T2,j0::T380,c0::T611]) (.node (685,[c0::d0::h5::T184]) (.node (682,[c0::d0::m0::T205]) .nil .nil) .nil) (.node (688,[j0::T437]) .nil .nil)))
def S5_43 : CT := (.node (701,[h0::T536]) (.node (697,[d0::f1::T394]) (.node (696,[c0::d0::m0::T207,c0::l4::T320]) (.node (693,[[d0,m0,g0,f0,w0,a5]]) .nil .nil) .nil) (.node (698,[i4::T370,c0::h5::l7::T195,c0::q27::T287]) .nil .nil)) (.node (704,[v1::T534,T703,v1::T275]) (.node (703,[c0::d0::h5::T164]) .nil .nil) (.node (705,[b0::d0::e0::T241]) .nil .nil)))
def R5_46 : CT := .node (690,[d0::T611,d0::e0::m0::T190]) S5_42 S5_43
def R5_47 : CT := .node (672,[T642]) R5_45 R5_46
def S5_44 : CT := (.node (712,[s2::T534]) (.node (710,[T468]) (.node (709,[T788]) (.node (707,[d0::m28::T189]) .nil .nil) .nil) (.node (711,[j2::T427,y1::T534]) .nil .nil)) (.node (717,[b0::T259,d0::f6::m0::T153]) (.node (716,[[c0,d0,a33,h5,j1,g0]]) (.node (714,[b0::T610,b0::e0::u4::T76]) .nil .nil) .nil) (.node (719,[m25::T436]) .nil .nil)))
def S5_45 : CT := (.node (730,[f1::T642,[j0,e0,g0,w0,w3,c1]]) (.node (725,[w19::T436]) (.node (724,[c0::d0::m0::T239]) (.node (723,[T690,d0::e0::x11::T189]) .nil .nil) .nil) (.node (726,[T759]) .nil .nil)) (.node (732,[r0::T544]) (.node (731,[j0::T508]) .nil .nil) (.node (733,[c0::f1::T386]) .nil .nil)))
def R5_48 : CT := .node (721,[d0::m0::f0::T241]) S5_44 S5_45
def S5_46 : CT := (.node (742,[b0::a22::T245]) (.node (739,[j0::T429]) (.node (738,[n0::T536]) (.node (735,[d0::f1::T124]) .nil .nil) .nil) (.node (740,[[b0,d0,e0,g0,w0,l18]]) .nil .nil)) (.node (747,[b0::T435]) (.node (745,[T652,d0::m0::p6::T10]) (.node (743,[r3::d0::m0::T207]) .nil .nil) .nil) (.node (750,[b0::d0::u5::T100]) .nil .nil)))
def S5_47 : CT := (.node (758,[T717,b0::q4::T361]) (.node (755,[o7::T465,a20::T494]) (.node (754,[[c0,d0,e0,f0,k1,z9]]) (.node (752,[c0::b12::T151]) .nil .nil) .nil) (.node (757,[r3::T285]) .nil .nil)) (.node (761,[T661]) (.node (759,[[c0,d0,m0,g0,f0,l18]]) .nil .nil) (.node (764,[j0::T628,j0::c0::a33::h5::T12]) .nil .nil)))
def R5_49 : CT := .node (751,[d0::a33::T124,f2::T427]) S5_46 S5_47
def R5_50 : CT := .node (734,[j0::e0::g0::c6::T74]) R5_48 R5_49
def R5_51 : CT := .node (706,[d0::h5::T390]) R5_47 R5_50
def R5_52 : CT := .node (643,[b0::d0::e0::T214]) R5_44 R5_51
def S5_48 : CT := (.node (773,[b0::c0::T275,b0::d0::e0::h7::T77,b0::T590]) (.node (770,[c0::m0::T152,b0::d1::T275]) (.node (769,[c0::d0::u5::T131]) (.node (768,[c0::d0::f1::T130]) .nil .nil) .nil) (.node (772,[c0::T630,b0::f1::e0::u4::T76,r0::d0::r5::T164]) .nil .nil)) (.node (777,[T680]) (.node (776,[T672,m4::T534]) (.node (775,[b0::d0::f1::T99]) .nil .nil) .nil) (.node (779,[T675]) .nil .nil)))
def S5_49 : CT := (.node (791,[T669,c0::f1::m0::T148,d0::m28::T415]) (.node (788,[i22::T584,[b0,c0,d0,e0,g0,u32],c0::d1::T383]) (.node (787,[v1::d0::f1::a28::T10]) (.node (784,[v1::T591]) .nil .nil) .nil) (.node (789,[T795,c0::d1::T287,c0::d0::m0::T234]) .nil .nil)) (.node (795,[v1::T331]) (.node (794,[T791,j0::T483,b0::e0::u4::T213,c0::u14::T245]) (.node (792,[b0::e0::u4::T214]) .nil .nil) .nil) (.node (798,[[b0,d0,e0,w0,m7,l18]]) .nil .nil)))
def R5_53 : CT := .node (782,[b0::T536,b0::T288,b0::r0::T258]) S5_48 S5_49
def S5_50 : CT := (.node (809,[c0::d0::h5::T11]) (.node (807,[j0::T589,T679,j0::e0::g0::y0::T74,[c0,d0,h5,g0,f0,n31]]) (.node (804,[d3::T535]) (.node (802,[T698]) .nil .nil) .nil) (.node (808,[T660,r3::T243,b0::r0::T309]) .nil .nil)) (.node (812,[c0::T380]) (.node (811,[x3::T465,p19::T436,T699]) (.node (810,[c0::e0::w6::T82]) .nil .nil) .nil) (.node (813,[c0::m0::u4::T195]) .nil .nil)))
def S5_51 : CT := (.node (820,[c0::h5::j1::T195]) (.node (818,[j0::d0::f1::T124]) (.node (817,[[c0,d0,m0,f0,m7,l18],c0::d0::h5::T204]) (.node (816,[b0::d0::e0::T234,j0::h1::T370]) .nil .nil) .nil) (.node (819,[T677]) .nil .nil)) (.node (824,[b0::c0::d0::u29::T0]) (.node (823,[j0::p0::T370]) .nil .nil) (.node (825,[j0::T553]) .nil .nil)))
def R5_54 : CT := .node (815,[d0::T380,z6::T465]) S5_50 S5_51
def R5_55 : CT := .node (801,[[b0,d0,e0,g0,e1,g32],c0::d0::t9::T85,c0::d0::g0::t6::T43]) R5_53 R5_54
def S5_52 : CT := (.node (838,[u19::T436]) (.node (836,[[b0,d0,f1,e0,g0,c17]]) (.node (834,[j0::d0::a33::T124]) (.node (833,[t3::T536]) .nil .nil) .nil) (.node (837,[d0::h5::T423]) .nil .nil)) (.node (841,[c0::d0::h5::T142]) (.node (840,[b0::d0::f1::T134,t4::T465,c0::d0::h5::T203]) (.node (839,[d2::T370,T723,c0::d0::f1::T186]) .nil .nil) .nil) (.node (842,[m4::T635,T799]) .nil .nil)))
def S5_53 : CT := (.node (855,[T641,b0::d0::T419,d0::e0::g0::q0::T66,z0::T434,[c0,d0,j1,g0,f0,v30],[b0,d0,e0,g0,g32,c1]]) (.node (852,[p19::T486]) (.node (849,[b0::r3::T309]) (.node (846,[c0::d0::e0::b12::T0,b0::y5::e0::s26::T10]) .nil .nil) .nil) (.node (853,[v1::T610]) .nil .nil)) (.node (858,[T496,c0::T557,j0::T634]) (.node (856,[z11::T465]) .nil .nil) (.node (861,[d0::e0::m0::T210,b0::d1::T331]) .nil .nil)))
def R5_56 : CT := .node (845,[T766,c0::m4::T344,r0::s0::T339]) S5_52 S5_53
def S5_54 : CT := (.node (872,[x9::T436,b0::T478]) (.node (870,[[c0,d0,h5,g0,f0,q24]]) (.node (867,[b0::d0::T331]) (.node (865,[e0::m0::T417]) .nil .nil) .nil) (.node (871,[[b0,d0,e0,w0,m7,e4]]) .nil .nil)) (.node (875,[c0::d0::x19::T85]) (.node (874,[T719,x0::b0::T249,[b0,d0,e0,g0,m6,e4],d0::e0::m0::T176,h1::b0::d0::T241]) (.node (873,[T697,b0::T387]) .nil .nil) .nil) (.node (876,[l1::T496]) .nil .nil)))
def S5_55 : CT := (.node (889,[n9::T597,b14::T465,[b0,e0,u4,g0,w0,l18]]) (.node (886,[c0::d0::T386]) (.node (885,[b0::c0::c25::T85]) (.node (883,[b0::T593,d0::T642]) .nil .nil) .nil) (.node (887,[[b0,d0,e0,g0,g32,a5]]) .nil .nil)) (.node (891,[j0::h2::T370]) (.node (890,[d0::h5::j1::T189]) .nil .nil) (.node (892,[r3::T555,r3::m4::T344]) .nil .nil)))
def R5_57 : CT := .node (880,[c0::d0::m28::T207,c0::d1::T386,c0::T642]) S5_54 S5_55
def R5_58 : CT := .node (864,[b0::c0::T331,c0::T541,j0::T622]) R5_56 R5_57
def R5_59 : CT := .node (829,[i4::T534]) R5_55 R5_58
def S5_56 : CT := (.node (900,[T657]) (.node (898,[T646,j0::d0::T380]) (.node (897,[T658,t0::T536]) (.node (895,[x0::T536,j0::c0::T380]) .nil .nil) .nil) (.node (899,[c0::m4::T358]) .nil .nil)) (.node (903,[c0::d0::h5::T206]) (.node (902,[l2::d0::m28::T189]) (.node (901,[b0::c0::g26::T85]) .nil .nil) .nil) (.node (905,[l2::T468,d0::h5::h7::T189]) .nil .nil)))
def S5_57 : CT := (.node (913,[y1::T430]) (.node (910,[T700,d0::k0::T321]) (.node (908,[T724,[c0,m0,u4,g0,f0,l18]]) (.node (907,[T725,b0::T625,d0::e0::h5::T211]) .nil .nil) .nil) (.node (912,[d0::f1::T325,d0::e0::T134]) .nil .nil)) (.node (916,[c0::f1::T379,a25::T436]) (.node (915,[T686]) .nil .nil) (.node (921,[v1::T536]) .nil .nil)))
def R5_60 : CT := .node (906,[d0::f1::e0::T165,d0::e0::q0::T76]) S5_56 S5_57
def S5_58 : CT := (.node (931,[T465,a0::T465,r0::T312,b0::T611]) (.node (926,[j0::e0::l7::T213]) (.node (925,[b0::d0::e0::u4::T76]) (.node (924,[d0::f1::e0::o2::T10,d0::e0::o2::T76]) .nil .nil) .nil) (.node (928,[T597]) .nil .nil)) (.node (938,[j0::T641,c0::d0::h5::T177]) (.node (936,[h0::T428]) (.node (932,[c0::a33::T379,[b0,d0,e0,w0,m7,k1]]) .nil .nil) .nil) (.node (939,[h2::T534]) .nil .nil)))
def S5_59 : CT := (.node (949,[l1::T465]) (.node (947,[j0::d0::y5::T100]) (.node (946,[l1::T597,c0::d0::h5::T8]) (.node (945,[y19::T436]) .nil .nil) .nil) (.node (948,[d0::f6::m0::g0::T78]) .nil .nil)) (.node (952,[i4::T495]) (.node (951,[[c0,d0,m0,f0,m7,k1]]) .nil .nil) (.node (955,[j0::T311,T681,d0::e0::m0::T192,h0::T470]) .nil .nil)))
def R5_61 : CT := .node (941,[j0::T496,[j0,d0,e0,g0,y0,m6]]) S5_58 S5_59
def R5_62 : CT := .node (923,[f3::T535]) R5_60 R5_61
def S5_60 : CT := (.node (966,[c0::d0::r5::T206]) (.node (963,[z35::T496]) (.node (962,[b0::e0::u4::g0::T80]) (.node (960,[b0::T455,h3::T434]) .nil .nil) .nil) (.node (964,[n9::T370,c0::d0::m0::T149,d0::f1::e0::q0::T76]) .nil .nil)) (.node (969,[m4::T572,d1::d0::e0::T218]) (.node (968,[j0::T542,b0::c0::e0::T148,[b0,d0,e0,g0,f0,g32],c0::d0::h5::T172]) (.node (967,[j0::s0::T342]) .nil .nil) .nil) (.node (970,[d0::f1::e0::T134,d2::T534]) .nil .nil)))
def S5_61 : CT := (.node (978,[r3::T282]) (.node (975,[r0::T434]) (.node (974,[c0::h5::T217]) (.node (972,[T745,c0::d1::T265,b0::r3::T259,c0::r4::T123]) .nil .nil) .nil) (.node (976,[b0::d0::f1::h29::T10]) .nil .nil)) (.node (981,[T710]) (.node (980,[b0::d0::e0::p6::T10]) .nil .nil) (.node (982,[d0::f1::e0::o2::T76]) .nil .nil)))
def R5_63 : CT := .node (971,[b0::e23::T245,T797]) S5_60 S5_61
def S5_62 : CT := (.node (994,[c0::d0::e0::T150,b0::d0::r5::T2]) (.node (991,[d0::e0::T401]) (.node (990,[d0::e0::m0::T214]) (.node (989,[c0::d0::f1::T123]) .nil .nil) .nil) (.node (992,[d0::T622,T702,b0::e0::u4::g0::T75]) .nil .nil)) (.node (999,[c0::d0::m0::T143]) (.node (997,[e0::u4::T165]) (.node (995,[d0::f1::m0::g0::T73,[j0,e0,g0,w0,c1,i1],j0::T573]) .nil .nil) .nil) (.node (1002,[d0::a33::T378]) .nil .nil)))
def S5_63 : CT := (.node (1014,[T649,[c0,h5,g0,f0,c1,z9]]) (.node (1011,[j0::T597,i4::T435]) (.node (1009,[x0::T596,c0::d1::T377]) (.node (1005,[T751,b0::c0::e0::T152]) .nil .nil) .nil) (.node (1012,[d0::h5::T415]) .nil .nil)) (.node (1016,[T765]) (.node (1015,[c0::d0::T377,e0::o2::T147]) .nil .nil) (.node (1019,[i4::T433,h2::T591,i4::T487]) .nil .nil)))
def R5_64 : CT := .node (1003,[T618]) S5_62 S5_63
def R5_65 : CT := .node (986,[d0::f1::T378,c0::d0::e0::m0::T11,d0::T634]) R5_63 R5_64
def R5_66 : CT := .node (957,[p9::T436]) R5_62 R5_65
def R5_67 : CT := .node (893,[c0::d0::h5::T157,[c0,d0,g0,f0,v30]]) R5_59 R5_66
def R5_68 : CT := .node (767,[d2::T465,j0::T464,T731,[c0,d0,f1,m0,g0,a6]]) R5_52 R5_67
def R5_69 : CT := .node (511,[[b0,c0,d0,e0,g0,t31]]) R5_37 R5_68
def S6_0 : CT := (.node (7,[b0::w22::T436,b0::s5::T506,b0::c0::d0::r4::T98,b0::t21::T519,b0::d0::e0::j5::T189,c0::d0::e0::h5::T163]) (.node (3,[b0::c0::d1::T273,b0::c0::d7::d0::o30::T0,b0::c0::d0::s0::T113,b0::c0::d0::e0::i18::T0,b0::c0::d0::e0::T234,b0::d0::e0::h7::T235,b0::d0::e0::g0::f0::T72,r0::d0::e0::m0::T142]) (.node (1,[x33::T661,x0::b0::r0::d0::e0::T26,v1::c0::d0::q5::T85,b0::r0::T432,b0::c0::d0::T313,b0::c0::d0::e0::r5::T8,b0::d0::q3::T316,u18::T436,i4::T572,k2::T528]) (.node (0,[f2::j0::T500,[b0,d0,e0,g0,w0,c1,e5],T740]) .nil .nil) (.node (2,[b0::y1::T471,c0::d0::e0::g0::y0::T62]) .nil .nil)) (.node (5,[j0::d0::f1::T326,b34::T661,f7::T706,l0::T669,b0::c15::T436,b0::c0::z8::T245,b0::c0::f1::e0::T148,c0::d0::j1::g0::q0::T41]) (.node (4,[n0::T689,p2::T767,b0::c0::d0::x25::T85,[b0,c0,d0,e0,g0,a36,f0],[b0,c0,d0,e0,g0,f0,c32],b0::c0::r4::T327,z0::T465,T734]) .nil .nil) (.node (6,[b0::d4::T572,b0::c0::d0::e0::h7::T57,b0::c0::d0::e0::T188,c0::d0::e0::T399,b0::c0::l4::T129]) .nil .nil))) (.node (11,[w9::T661,l1::T649,j2::T668,j2::T704,h1::T785,c0::d0::m0::j1::T183]) (.node (9,[[x0,b0,c0,d0,e0,g7,f0],b0::v0::T448,b0::d4::T436,[b0,c0,d0,e0,g0,k36,f0],t0::q1::T572,c0::m4::T533]) (.node (8,[y19::T770,t4::T754,c0::d0::e0::o2::T203,b0::T579]) .nil .nil) (.node (10,[x0::b0::c0::r4::T137,x0::T739,p2::T756,b0::r3::T543,b0::c0::x18::T245,b0::c0::d0::e0::f6::T7,b0::c0::d0::e0::T128,[b0,c0,d0,e0,g0,s6,g18],b0::c0::d0::h5::T179,b0::z2::T572,c0::d0::e0::g12::T131,c0::T800]) .nil .nil)) (.node (13,[w11::T756,n1::T742,b0::g4::T433,b0::g4::T487,b0::T735]) (.node (12,[j0::c0::T553,b0::r0::T457,b0::r0::d0::e0::T188,b0::c0::d0::g33::T137,[b0,c0,d0,e0,g0,i6,k15],b0::d0::f1::T390,t0::T739,z11::T756,c0::d0::s0::e0::w27::T0]) .nil .nil) (.node (14,[j2::T651,n0::T712,v1::d0::T638,b0::d0::e0::h21::T189,c0::d0::j4::T340]) .nil .nil))))
def S6_1 : CT := (.node (23,[f9::T661,h2::T784,[b0,c0,d0,e0,g0,q14,f0],b0::T778,v19::T744,c0::d0::e0::g0::e7::T33,[b0,c0,d0,e0,g0,n33],b0::d0::e0::p24::T0]) (.node (19,[j0::p9::T436,j0::c0::m1::T245,j0::c0::d0::e0::m33::T0,n1::T776,h1::s2::T483,l2::T766,b0::r0::T503,b0::g4::T436,b0::i22::T556,b0::d0::e0::c4::T166]) (.node (17,[j2::T648,j0::T681,v1::T780,b0::c0::d0::e0::h21::T0,b0::c0::d0::e0::g0::T24,j0::T444,j0::T502]) (.node (16,[l0::T698,b0::g4::T572,[b0,z0,d0,e0,g0,o6,w0],b0::c0::e0::c4::T166,[c0,q1,d0,e0,g0,f0,e13]]) .nil .nil) (.node (18,[p0::T785,[b0,c0,d0,e0,g0,f0,u32],b0::d3::T533,[b0,d0,e0,g0,f0,g6,w0]]) .nil .nil)) (.node (21,[h20::T661,x2::T776,b0::c0::d0::e0::u0::T56,b0::c0::d0::e0::b7::T57,b0::c0::d0::e0::T180,c0::g5::T556]) (.node (20,[p3::T664,f36::T661,[f7,b0,c0,d0,e0,g0,t33],b0::c0::T547,b0::c0::d0::e0::i15::T0,[b0,d0,e0,g0,f0,q2,w0],c0::k31::T514,[c0,c2,d0,e0,g0,f0,k13],c0::d0::j4::T324,[b0,c0,d0,e0,g0,v33]]) .nil .nil) (.node (22,[x3::T695,j0::c0::d0::e0::T139,l0::T660,s19::T700,b0::p26::T471,b0::c0::d0::e0::z28::T0]) .nil .nil))) (.node (27,[f2::T684,b0::c0::d7::T309,b0::c0::r4::e0::T137,b0::c0::u5::T405,b0::c0::e0::u4::T195,t0::q1::T543,c0::g5::T540,c0::d0::e0::f6::T206,j0::T494]) (.node (25,[l0::T699,b0::i22::T540,b0::c0::d0::f30::T101,b0::c0::e0::u4::T200,s2::T780,[i4,c0,d0,e0,g0,f0,o32],c0::q1::T531]) (.node (24,[b0::v0::T445,b0::d4::T448,b0::c0::d0::v26::T85,y1::T780,c0::q1::d0::T304]) .nil .nil) (.node (26,[n0::T673,b0::c0::b1::T295,b0::i0::T572,[b0,c0,d0,e0,g0,r33]]) .nil .nil)) (.node (29,[v6::b0::c0::d0::e0::T34,b0::b5::T475,b0::g4::c0::T317,b0::c0::g5::d0::T142,[b0,c0,b6,d0,e0,g0,w1],b0::T742,b0::c0::d0::e0::T127,[b0,c0,d0,e0,g0,i34,f0],b0::c0::d0::s29::T157,z19::T763,c0::d1::T555,c0::d0::s0::T339,c0::T799]) (.node (28,[h1::b0::d0::q5::T189,y13::T658,b0::h26::T436,[b0,c0,d0,e0,g0,q17,f0],c0::d0::e0::w2::T186]) .nil .nil) (.node (31,[h1::b0::c0::d0::q5::T0,y13::T657,b0::d13::T436,[b0,c0,d0,e0,f0,m7,l18],b0::d0::e0::f6::T132,b0::d0::e0::e2::T189,[b0,d0,e0,g0,e1,f0,g32],c0::z4::T556,[c0,d0,e0,g0,t31,u2]]) .nil .nil))))
def R6_70 : CT := .node (15,[n2::T715,b0::r0::d4::T245,b0::T750,z35::T465,b0::T470]) S6_0 S6_1
def S6_2 : CT := (.node (40,[j0::c0::z4::T363,j0::T775,j0::c0::e0::g0::y0::T51,d2::T792,b0::c0::d0::t24::T85,b0::T789,c0::d0::e0::r6::T164,d0::e0::j1::T412]) (.node (36,[j0::c0::T576,x0::T752,b0::r3::T486,[b0,c0,d0,g0,f0,x5,a18],T662]) (.node (34,[j0::c0::d1::T265,j0::T745,j0::c0::T551,b0::e23::T560,b0::c0::d0::T334,o31::T746,c0::d0::y5::e0::o20::T0]) (.node (33,[j0::d0::e0::T420,l0::T677,b0::z0::T455]) .nil .nil) (.node (35,[q9::T648,j0::c0::k0::T351,x0::T671,b0::v0::T486,b0::r0::T518,b0::e3::T574,[b0,r3,d0,e0,g0,e1,g32],b0::c0::k4::e0::T196,b0::c0::d0::k5::T187,b0::c0::d0::e0::b7::T58,b0::T776,c0::m4::T560,[c0,d0,e0,g0,f0,g1,u2]]) .nil .nil)) (.node (38,[x34::T661,r0::T766,t0::T752]) (.node (37,[j0::d0::e0::g0::f0::T67,b0::t0::T447,[b0,c0,d0,e0,g0,f0,v17],b0::d0::e0::u3::T169,c0::z4::T540]) .nil .nil) (.node (39,[b0::r3::T529,[b0,c0,d0,e0,g0,f0,p11],c0::k25::e0::g0::q0::T62]) .nil .nil))) (.node (44,[b0::c0::i0::T258,[b0,c0,d0,e0,g0,f0,k18],b0::d3::T560]) (.node (42,[p19::c0::T529,b0::c0::d0::T419]) (.node (41,[s9::T648,b0::v0::T432,b0::f3::T549,c0::k2::T559]) .nil .nil) (.node (43,[j0::T710,o11::T661,b0::d0::s0::T366,b0::d0::T640,c0::d0::e0::j1::T164,c0::d0::g0::q0::T41]) .nil .nil)) (.node (46,[h1::T715,b0::c0::T586,c0::d0::e0::m0::r6::T0,d0::e0::m0::j1::T189]) (.node (45,[z0::T745,c0::k25::e0::m0::T206,c0::d0::h4::T340,T794]) .nil .nil) (.node (47,[k9::T648,l2::T697,h2::c0::d0::T315,b0::t3::T534,b0::w25::T542,b0::c0::r4::e0::T188,c0::d0::e0::u0::T163]) .nil .nil))))
def S6_3 : CT := (.node (56,[j0::p0::T495,b0::c0::d0::e0::v5::T11,d0::e0::m0::T424,j0::T471]) (.node (52,[[h1,b0,c0,d0,e0,s6,i1],b0::v0::T457,b0::c0::d0::y5::e0::T7,b0::d0::q5::T418,[b0,d0,e0,g0,f0,k6,w0]]) (.node (50,[h1::T746,l2::T729,b0::y15::T436,b0::c0::d0::k0::T97,[b0,c0,d0,e0,g0,o0,m6],d0::e0::g0::q0::T237]) (.node (49,[j0::h1::T495,n1::T762,[b0,c0,d0,f1,f0,g1,m7],b0::c0::d0::e0::t6::T57,c0::d0::e0::m0::T157,c0::d0::m0::T183]) .nil .nil) (.node (51,[b10::T661,j0::c0::d0::f1::T123,h14::T661,b0::c0::d0::e0::t36::T0,[b0,c0,d0,e0,g0,e36,f0],b0::c0::y4::T363,b0::c0::e0::v5::T171,b0::c0::e0::a1::T170,r0::c0::T557,c0::c2::T546,c0::d0::h4::T324,c0::d0::k0::T322,c0::d0::e0::g0::q0::T33]) .nil .nil)) (.node (54,[f2::T651,l1::T662,s18::T661,d2::T784,b0::z0::T517,b0::c0::d0::T331,b0::x6::T572,c0::m4::T293]) (.node (53,[p0::T715,f34::T661,l28::T661,[b0,c0,d0,e0,g0,x14,f0],[b0,c0,d0,e0,g0,f0,c18],b0::d0::e0::j24::T181,c0::d0::f1::T337,c0::d0::e0::g0::q0::T62]) .nil .nil) (.node (55,[l2::c0::T626,c19::T717,b0::v3::T572,b0::c0::d0::i26::T85,b0::c0::d0::q5::T184,[b0,c0,d0,e0,g0,f0,k6],b0::c0::d0::a1::T239,b0::d5::T592,c0::o25::T556,c0::d0::e0::q31::T164,d0::e0::h7::T412]) .nil .nil))) (.node (60,[n1::T782,[b0,c0,d0,e0,g0,f0,g36],b0::d0::l4::T353]) (.node (58,[j0::c0::d0::e0::n6::T0,c19::T661,[b0,v0,c0,d0,e0,g0,k6],b0::t0::c0::d0::p5::T0,b0::v3::T436,b0::d1::T592,b0::d0::s0::T371,c0::r19::T533,c0::d0::e0::h7::T164]) (.node (57,[f2::T648,p0::T746,b0::i4::T465,b0::r3::x18::T245,b0::c0::d1::T307,b0::c0::x6::T245,b0::c0::l4::T310,b0::c0::l4::T353,[b0,d0,e0,g0,f0,w0,g36],r0::c0::T541,c0::d0::e0::t5::T164,j0::T451]) .nil .nil) (.node (59,[l0::T766,b0::c0::i0::T255,c0::d0::e0::m0::T206]) .nil .nil)) (.node (62,[b0::a22::T565,b0::c0::d0::T298,b0::d0::e0::k3::T189,i4::T749,[c0,d0,e0,g0,q0,f0,s6],a22::T556]) (.node (61,[a20::T763,x0::T664,b0::z0::c0::d0::y5::T0,[b0,c0,d0,e0,g0,a6,c1],b0::c0::T592,b0::b1::T572,b0::d0::e0::u0::T208,c0::d0::e0::o2::T157,d0::e0::m0::h7::T189]) .nil .nil) (.node (63,[l2::T748,b0::t0::T440,b0::c0::x6::T272,b0::c0::d0::T307,c0::d0::e0::m0::T145]) .nil .nil))))
def R6_71 : CT := .node (48,[n1::T743,i25::T724,l2::T654,c0::d0::T379]) S6_2 S6_3
def R6_72 : CT := .node (32,[n0::T718,[b0,c0,d0,e0,g0,e34,f0],b0::c0::d0::l5::T195,b0::d0::e0::g0::T228]) R6_70 R6_71
def S6_4 : CT := (.node (72,[d2::T495]) (.node (68,[[h1,b0,d0,e0,g0,s6,e17],b0::r0::c0::T335,i4::T741,c0::d0::e0::m0::T182]) (.node (66,[b0::r0::T485,b0::y31::T508,t3::T750,c0::d0::h5::T205]) (.node (65,[b0::u22::T436,b0::T762,[b0,c0,d0,e0,b7,o0,k1],b0::c0::d0::e0::z14::T0,[b0,c0,d0,e0,g0,g6,o0],T427]) .nil .nil) (.node (67,[h0::T656,j2::T713,j0::T751,j0::d0::T627,x0::b0::r0::T249,b0::b5::T436,b0::r0::T592,b0::T774,[b0,c0,d0,e0,g0,f0,o9],c0::j21::T546,[c0,d0,e0,g0,q0,f0,t10],b0::c0::T291,T726,c0::k25::T340]) .nil .nil)) (.node (70,[j0::T761,b0::c0::i0::T309,b0::c0::T593,b0::d0::e0::p5::T189,b0::d0::e0::u3::T184,[b0,d0,e0,u0,g0,f0,k6]]) (.node (69,[b0::s2::T447,b0::c0::d0::s22::T85,b0::c0::d0::w10::T85,[b0,c0,d0,g0,f0,s6,i1],[b0,c0,d0,g0,f0,x5,k1],[b0,c0,d0,g0,f0,g1,m7]]) .nil .nil) (.node (71,[h1::b0::y3::T257,b0::r0::T548,b0::c0::d0::e0::w13::T0]) .nil .nil))) (.node (76,[h2::T763,b0::r3::T518,b0::c0::d0::k0::T89,b0::T782,b0::c0::r4::T351,b0::d0::q5::T390,b0::d0::e0::u0::T215,j0::c0::s4::T85]) (.node (74,[r2::T671,h1::T666,[b0,c0,d0,e0,g0,f0,a18],b0::c0::e0::a1::T166,i4::T769,c0::k2::T570]) (.node (73,[f2::j0::T461,h0::T690,j0::r0::T493,[j0,c0,e0,g0,f0,g1,c1],b0::v3::T543,b0::c0::d0::f1::T133,b0::c0::d0::l6::e0::T7,b0::c0::d0::e0::p5::T0,b0::d0::T639,v14::T767,[c0,d0,e0,m0,g0,f0,t10],c0::d0::e0::j1::w2::T13,c0::d0::e0::b7::T164,j0::T528,T693,c0::k25::T324]) .nil .nil) (.node (75,[b0::c0::c25::T245,[b0,c0,d0,e0,g0,r35,f0],b0::c0::l4::T327,b0::c0::e0::g0::l27::T40]) .nil .nil)) (.node (78,[j0::T765,b0::c0::d0::n25::T85,b0::d0::e0::g0::m2::T46,v0::T766,c0::d0::e0::q0::T29,T801]) (.node (77,[j0::c0::d0::T377,n0::c0::T582,b0::c0::d0::e0::T140,c0::T643]) .nil .nil) (.node (79,[b0::c0::b1::T258,b0::c0::d0::q5::T131,b0::c0::y5::e0::s26::T0,b0::d5::d0::d23::T85,c0::d0::e0::m0::b7::T0,c0::d0::e0::w2::T171,T708]) .nil .nil))))
def S6_5 : CT := (.node (88,[z6::T792,l0::T719,b0::e23::T577,b0::g26::T572,b0::d0::e0::u3::T164,y1::c0::d0::k10::T85,i4::T770,m22::T767,c0::d0::p4::T340,[c0,d0,e0,m0,g0,t31,f0],[c0,d0,e0,l7,g0,l21,f0],c0::d0::e0::g0::q0::T37]) (.node (84,[j0::c0::d0::e0::n7::T0,v1::T744,v1::T747,v1::T779,c0::f19::T245,T798]) (.node (82,[b0::r0::T580,b0::r3::T569,b0::c0::e0::w2::T166,b0::d0::e0::c4::T203,[c0,d0,e0,g0,q0,t31,f0]]) (.node (81,[a0::T767,j0::z1::T436,p0::T666,v1::d1::T572,v1::d0::T608,b0::c0::T565,T767]) .nil .nil) (.node (83,[[j0,c0,e0,g0,f0,c1,i2],b0::r0::e0::u0::T156,b0::e25::T436,b0::c0::d0::y4::T97,b0::c0::d0::b20::T85,b0::c0::T596]) .nil .nil)) (.node (86,[x4::T717,b0::c0::d0::e0::p36::T2]) (.node (85,[b0::c0::g26::T353,b0::c0::d0::d23::T85,b0::c0::d0::u8::T85,[c0,d0,e0,g0,q0,f0,z31],c0::i20::T245]) .nil .nil) (.node (87,[a0::T756,h0::c0::T517,j0::z0::T465,j0::T734,l0::T697,v1::v0::T449,b0::c0::i0::T273,i4::c0::T334,T756]) .nil .nil))) (.node (92,[h1::T684,b0::c0::r8::T245,[b0,c0,d0,l7,g0,f0,s30],s2::T744,s2::T747,s2::T779,c0::m4::k0::T340,c0::k2::T556,c0::e0::g0::q0::T226]) (.node (90,[v1::r0::T572,b0::c0::e0::g0::e1::T53]) (.node (89,[x4::T661,z0::T765,c0::m4::T577,T670,T705]) .nil .nil) (.node (91,[f2::T674,j0::n2::T436,j0::c0::e0::g0::q0::T51,n19::T727,n1::T783,n0::T703,b0::c0::t23::T245,b0::c0::g26::T245,[b0,d1,d0,e0,g0,q6,c17],y1::T744,y1::T747,y1::T779,n3::T767]) .nil .nil)) (.node (94,[x0::y1::T456,g3::T742,y19::T786,b0::c0::b1::T255,b0::c0::d1::T330,b0::c0::d0::e0::i30::T0,[b0,c0,d0,e0,g0,q6,c17],b0::c0::s0::T330,b0::c0::T625,b0::d0::e0::T384,z0::T740,c0::c2::T559,c0::d0::p4::T324,c0::d0::e0::m0::T177]) (.node (93,[e14::T661,v1::T728,b0::c0::d0::l4::T95,b0::c0::d0::e0::n5::T2,[b0,c0,d0,e0,f0,o0,m7],b0::c0::d0::m0::T200,c0::d0::f1::e0::T165]) .nil .nil) (.node (95,[h0::j0::c0::T303,h0::T652,[b0,c0,d0,e0,f0,m7,v17],[b0,c0,d0,l5,g0,f0,i14]]) .nil .nil))))
def R6_73 : CT := .node (80,[p0::b0::T573,b0::c0::b1::T278,c3::T734]) S6_4 S6_5
def S6_6 : CT := (.node (104,[x0::b0::T566,b0::c0::y4::T336,b0::d0::e0::g0::T235]) (.node (100,[b0::c0::d0::u5::T151,b0::c0::d0::e0::p6::T12,b0::c0::d0::T330,[b0,c0,d0,e0,g0,w8,f0],b0::c0::d0::e0::T185,y1::T728]) (.node (98,[j0::z35::T465,[b0,c0,d0,e0,g0,f0,s36],b0::d3::T577,q21::T741,z0::T734,c0::k2::T540,c0::e0::m0::T416]) (.node (97,[h0::x2::T436,j0::c0::e0::T391,b0::d0::T625,b0::d0::j1::c4::T183,n3::T756,c0::z2::T555]) .nil .nil) (.node (99,[a0::T754,l1::T767,j0::v2::T436,p0::T684,v1::d0::e0::T396,b0::c0::d1::T284,b0::c0::d0::s0::T129,b0::c0::d0::e0::i8::T0,b0::c0::d0::l5::T189,c0::d0::f1::T325,a20::T436,v1::T517,c0::d0::k5::T131,T754]) .nil .nil)) (.node (102,[v1::T758,b0::T730,c0::d0::e0::m0::T8,c0::d0::n5::T131]) (.node (101,[[j0,c0,d0,e0,g0,y6,f0],[d2,c0,d0,e0,g0,k34,f0],[b0,d0,e0,g0,w0,c1,w4],s2::T728,[c0,d0,e0,g0,q0,t6,f0]]) .nil .nil) (.node (103,[b14::T655,h1::T741,v2::T701,b0::r0::T492,b0::c0::d0::r5::T151]) .nil .nil))) (.node (108,[h0::T717,b0::r0::T467,[c0,d0,e0,m0,g0,f0,o32]]) (.node (106,[n2::T709,b0::v0::T485,b0::f32::T528,b0::d0::e0::o2::T135,w19::T483,b0::T497]) (.node (105,[l1::T756,b0::v0::T478,b0::c0::b1::T309]) .nil .nil) (.node (107,[j0::c0::d0::e0::T129,h1::b0::c0::d0::T239,x0::b0::n3::T245,d2::T763,[n0,c0,d0,e0,g0,o0,k1],x2::c0::T582,b0::v0::T592,b0::d4::T586,b0::c0::b1::T373,b0::c0::d5::T367,b0::c0::d0::f1::g0::T70,[b0,c0,d0,y5,g0,f0,z5],b0::T783,c0::d0::e0::m0::T175,c0::d0::a1::T413]) .nil .nil)) (.node (110,[j0::d0::T606,j0::d0::e0::g0::T224,[p0,b0,d0,e0,g0,g6,z13],p0::T741,f20::T661,n0::T690,p20::T661,s2::T758]) (.node (109,[m14::T661,x0::T714,d2::c0::d0::T314,y1::T758,b0::f3::T255]) .nil .nil) (.node (111,[[t1,b0,c0,d0,e0,g0,a6],l1::b0::c0::T303,x1::b0::c0::d0::e0::T16,p1::b0::c0::d0::T120,h0::j0::T491,h0::b0::T431,h0::T661,g3::d0::T631,l0::T658,b0::t0::T534,b0::r3::T519,b0::c0::d0::e0::t12::T0,c0::d0::f1::e0::o2::T10,c0::d0::e0::g0::u6::T20,h2::T572,c0::d0::e0::w2::T13,[c0,d0,e0,g0,q0,g6]]) .nil .nil))))
def S6_7 : CT := (.node (120,[p3::T689,b0::d0::q3::T332,c0::d0::e0::m0::T186]) (.node (116,[b0::c0::d0::a8::T85,b0::T787,b0::c0::d0::h5::T184]) (.node (114,[s7::T648,l0::T657,b0::t0::T439,b0::c0::n32::T245,c0::d0::m26::T340,c0::d0::m0::s1::T151,j0::T490,T659,T732]) (.node (113,[d8::T661,j0::c0::b1::T254,j0::c0::k4::T245,j0::T768,b0::d0::e0::g0::f0::T81,c0::i0::T555,c0::d0::m0::T406,c0::d0::e0::w6::T57]) .nil .nil) (.node (115,[x0::y1::T471,T683,T738,c0::d1::T282,c0::d0::T312,c0::T597]) .nil .nil)) (.node (118,[[b0,d0,e0,g0,f0,w0,y2],c0::d0::e0::g0::q0::T32]) (.node (117,[j2::T752,b0::r25::T517,b0::c0::d0::l5::T138,b0::c0::e0::g0::c5::T27,b0::d0::e0::p6::z23::T0,c0::d0::e0::m0::T162,c0::d0::e0::m0::T4]) .nil .nil) (.node (119,[j0::h1::T572,j0::T662,m5::T717,b0::d0::e0::g0::m6::T77,c0::d0::e0::m0::x26::T0,c0::d0::e0::g0::w6::T40]) .nil .nil))) (.node (124,[j0::h2::T495,l0::T700,h2::n3::T436,b0::c0::d0::e0::r16::T0,b0::d0::k0::T319,c0::d0::e0::m0::T172,r0::T465]) (.node (122,[j0::h1::T436,[h1,b0,c0,d0,e0,y6,f0],l0::T724,m5::T661,b0::d4::T592,b0::c0::b1::T273,[b0,c0,d0,e0,g0,m6,k1],[b0,c0,e0,u4,g0,f0,l18],c0::d0::e0::h5::T139,j0::T447,c0::T604]) (.node (121,[l0::T725,b0::c0::T582,y11::T756,i4::T474]) .nil .nil) (.node (123,[p0::T668,p0::T704,b0::e16::T436,b0::c0::n8::T245,b0::c0::r26::T295,b0::c0::s4::T332,b0::c0::d0::e0::e31::T0,b0::c0::y4::e0::T182]) .nil .nil)) (.node (126,[h0::T672,j0::p0::T572,h1::T701,t2::T717,b0::c0::l34::T245]) (.node (125,[z6::T790,h2::c0::T636,b0::c0::d0::e0::i33::T0,[b0,c0,d0,e0,g0,f0,s32],b0::d0::l6::T326]) .nil .nil) .nil)))
def R6_74 : CT := .node (112,[[b0,c0,d0,e0,g0,f0,l31],b0::c0::e0::u0::T146,b0::T628]) S6_6 S6_7
def R6_75 : CT := .node (96,[[c0,d0,e0,g0,q0,m6],d0::e0::o2::T189]) R6_73 R6_74
def R6_76 : CT := .node (64,[f2::c0::T523,h0::n0::T572,b0::b5::c0::d0::e0::T29,b0::b5::T572,b0::l3::T522,b0::r0::b1::T310,b0::t4::c0::d0::T145,b0::c0::b1::d0::f1::T7,b0::T743,b0::c0::d0::t5::T203,[b0,d0,e0,g0,f0,w0,o9],c0::d0::e0::m0::T158]) R6_72 R6_75
def S6_8 : CT := (.node (135,[j0::c0::d0::e0::g0::T14,v1::T714,[b0,c0,d0,e0,g0,f0,z15],b0::d0::e0::j1::T161,b0::d0::f24::T85,b0::d0::c4::T183]) (.node (131,[j0::c0::d0::T379,b0::c0::d0::f0::g1::T83,c3::T753,c0::l14::T530,j0::c0::z4::T85,c0::T645]) (.node (129,[h0::T675,j0::p0::T436,[p0,b0,c0,d0,e0,y6,f0],l0::T686,t2::T661]) (.node (128,[j0::d0::e0::u0::T169,x0::T750,b0::r3::T565,r3::T556,c0::r4::T324]) .nil .nil) (.node (130,[n0::c0::T567,v1::v0::T572,[b0,c0,d0,e0,g0,o6,w0],t0::T750,i4::T793]) .nil .nil)) (.node (133,[h0::c0::b6::T245,v12::T661,p0::T701,n0::e3::T436,v1::T727,b0::q11::T436,[b0,c0,d0,e0,g0,f0,g8],b0::c0::l4::e0::T180,b0::b23::T549,c0::d6::T540,c0::d0::e0::w2::T195,c0::d0::h5::T138]) (.node (132,[j0::f23::T436,n1::T656,b0::a15::T436,b0::c0::d0::j27::T85,b0::c0::u5::T330,b0::c0::e0::u4::m15::T0,y1::c0::d0::e0::T137]) .nil .nil) (.node (134,[h0::b0::z3::T245,b0::c0::d0::h5::T164,r3::T540]) .nil .nil))) (.node (139,[u18::T780,b0::s11::T436,[b0,c0,d0,e0,g0,q2,k1],c0::y3::T556,c0::d0::f1::T340,b0::y4::T353,c0::d0::e0::q0::T56,d0::f1::T384]) (.node (137,[[x2,c0,d0,e0,g0,o0,k1],b0::c0::a31::T245,[b0,c0,d0,e0,g0,g6,k1],b0::f3::T533,[b0,d0,e0,g0,f0,q6,c17]]) (.node (136,[j0::r1::T436,j0::c0::d0::e0::T167,d0::f1::T633]) .nil .nil) (.node (138,[j0::T753,b0::h3::T455,y1::c0::T529]) .nil .nil)) (.node (141,[h0::T669,b0::p8::T436,b0::c0::i0::T307,[b0,c0,d0,b7,g0,f0,m30],b0::d0::e0::c4::g9::T0,s2::T727,b0::T468]) (.node (140,[b0::i4::T498,[b0,c0,d0,e0,g0,f0,p10],b0::T788,b0::c0::f1::u4::T184,b0::c0::e0::p6::T195,y1::T727,c0::d0::e0::h5::T179]) .nil .nil) (.node (142,[a0::T695,p3::T673,b0::i0::T592,i4::T780,c0::d1::d0::v5::T164,d0::f1::T621,d2::T572,T695,c0::d0::e0::n21::T0]) .nil .nil))))
def S6_9 : CT := (.node (151,[b0::c0::d0::l24::T85,[b0,c0,d0,e0,g0,o0,k1],i4::c0::k0::T324,c0::c2::T540,b0::c0::d0::h29::T0]) (.node (147,[j0::c0::d0::e0::T119,b0::c0::d0::f30::T85,b0::c0::d0::e0::j36::T0,b0::c0::l4::T351,c0::d21::T530,c0::d0::e0::g0::q0::T48]) (.node (145,[n0::T717,c0::y3::T540,c0::c2::T556,c0::d0::f1::T324,l0::T465,T655,c0::d0::e0::T133]) (.node (144,[h17::T661,b0::c0::m1::T249,b0::c0::m27::T245,c0::q1::T546,[d0,e0,g0,q0,f0,w0,w1]]) .nil .nil) (.node (146,[j0::T777,b0::c0::y3::T296,b0::c0::d0::v15::T85,b0::c0::d0::r5::T169,b0::c0::d0::u0::T167]) .nil .nil)) (.node (149,[j0::c0::d0::h5::T205,[b0,c0,d0,g0,f0,m30]]) (.node (148,[t1::T710,f2::b0::T490,x3::T721,v2::b0::c0::d0::e0::T19,z6::T757,n2::b0::c0::d0::T128,l0::n0::T469,n0::T661,b0::v0::T467,b0::r0::T462,b0::c0::r4::T362,b0::d0::e0::g0::o0::T77,c0::b1::T555,c0::d1::d0::m0::T149,j0::T440,b0::d0::h29::T189]) .nil .nil) (.node (150,[j0::c0::d0::e0::g0::T19,b0::m25::T436,b0::c0::e0::g0::c5::T42,b0::d0::e0::h7::T161,c0::d0::l5::T392,[d0,e0,m0,g0,f0,w0,w1]]) .nil .nil))) (.node (155,[j0::c0::T542,h1::T688,x0::T706,f7::T661,b0::c0::e20::T245,b0::c0::d0::f26::T85,b0::c0::d0::e0::u11::T0,[b0,c0,d0,e0,g0,f0,g32],b0::c0::d0::m0::T239,[b0,d0,e0,g0,f0,w0,o15],c0::m3::T556,b0::T589]) (.node (153,[b0::r0::T455,b0::a26::T506,b0::c0::i0::c25::T85,b0::d0::e0::r14::T189,c0::d0::e0::m0::T191]) (.node (152,[h0::T698,h1::b0::c0::d0::u5::T0,z6::c0::j27::T324,f7::T717,y1::c0::d0::e0::T188]) .nil .nil) (.node (154,[d2::c0::r21::T245,b0::s5::T572,b0::r3::T581,d0::f1::e0::o2::T189]) .nil .nil)) (.node (157,[f2::T752,h0::T679,h1::b0::c0::d0::e0::T25,p0::f3::T556,v6::b0::T559,b0::t0::T506,b0::s5::T436,b0::T759,c3::T767,c0::d0::f1::T323,[c0,d0,e0,m0,g0,n35,f0],c0::d0::e0::o2::T56]) (.node (156,[x1::T717,j0::c0::d0::e0::T196,[j0,c0,d0,e0,g0,c6,k1],w19::T661,b0::i22::T583,b0::c0::i27::T245,b0::c0::d0::e0::r14::T0,c0::d1::T525,c0::m4::T530,c0::m4::T572,c0::d0::e0::g0::q0::T29,c0::d0::m0::g0::y0::T59]) .nil .nil) (.node (158,[h0::T660,[j0,c0,d0,e0,g0,f0,e6],b0::e23::T436,b0::c0::d0::e0::T148,[b0,c0,d0,e0,g0,f0,o15],c0::T797,q4::T801]) .nil .nil))))
def R6_77 : CT := .node (143,[h0::T773,j0::d0::e0::T418,b0::v0::T492,b0::c0::e27::T257,c0::d0::k0::T320]) S6_8 S6_9
def S6_10 : CT := (.node (167,[j0::T798,x4::T723,y12::T661,b0::e11::T436,b0::m29::T436,b0::c0::d0::e0::t20::T0,b0::c0::d0::e0::p6::T10,c0::q4::T540,[c0,d0,e0,g0,f0,a4,u2]]) (.node (163,[p0::f3::T540,k21::T661,n0::T672,b0::t0::T473,b0::r3::T587,b0::f3::T560,b0::s4::T606,b0::d0::q3::T343,c3::T756]) (.node (161,[j0::T801,x0::T689,f7::b0::T430,b0::c0::r26::T245,[b0,c0,d0,e0,g0,f0,g15],b0::c0::j4::T332,c0::q4::T556,c0::m3::T540]) (.node (160,[j0::c0::T558,c3::d0::T605,c3::T798]) .nil .nil) (.node (162,[j0::T708,p0::T688,c0::d0::e0::m0::g0::T29,d0::e0::g0::q0::T225]) .nil .nil)) (.node (165,[h1::T793,z6::T785,x0::d0::e0::m0::T169,v1::i0::T572,b0::c0::c13::T245,b0::c0::d0::y5::T239,[b0,c0,d0,e0,f0,m7,k1],b0::d3::T524,b0::d3::T530,b0::d3::T572,r0::T745,o5::c0::e20::T245,c0::d1::T620,c0::d0::e0::m0::j1::T13,c0::d0::T632,c0::s0::T620]) (.node (164,[j0::T767,n0::T680,b0::c0::f1::T386,[c0,d1,d0,e0,g0,q0,q6],q4::T798,v0::T465,c0::d0::e0::i28::T0]) .nil .nil) (.node (166,[[b0,c0,d0,e0,g0,q6,n13],c0::d0::m0::a1::T157,b0::d0::e0::q23::T0]) .nil .nil))) (.node (171,[x0::T712,d2::c0::d0::T406,v1::d0::e0::g0::T228,[b0,c0,d0,e0,g0,k6,k1],[b0,d0,e0,g0,f0,a6,w0],c0::g2::T556,c0::d0::T620,b0::T521]) (.node (169,[h0::T677,d20::T661,b0::c0::x6::T307,b0::c0::d0::e0::a1::T6]) (.node (168,[v1::T742,b0::c0::b6::T260,b0::c0::T517,[b0,c0,d0,e0,g0,f0,p33],b0::c0::e0::g0::q0::T22,[b0,d3,d0,e0,g0,q12,f0],d0::e0::m0::T415]) .nil .nil) (.node (170,[n17::T661,j0::T756,b0::c0::d0::u29::T201,b0::y3::T531,c0::d1::d0::e0::m0::T11,c0::d0::e0::T375,c0::d0::a1::g0::q0::T62]) .nil .nil)) (.node (173,[a0::T716,n1::T717,x0::b0::c3::T245,b0::t0::T522,b0::z0::T508,b0::t28::T517,[b0,d0,e0,g0,f0,o6,w0],c0::d0::T634,T716]) (.node (172,[h1::b0::y3::T274,h1::T713,p0::T793,h2::T749,b0::s5::T543,b0::c0::d0::v5::k16::T0,z0::T801,c0::d0::e0::f5::T164]) .nil .nil) (.node (174,[x1::T672,[j0,c0,d0,e0,g0,g7,f0],v1::T776,b0::r0::T517,b0::e3::T572,b0::c0::T567,b0::c0::e0::m0::T166,[b0,d0,e0,g0,f0,o3,e4],c0::m4::T543]) .nil .nil))))
def S6_11 : CT := (.node (183,[x0::T673,b0::z0::T446,b0::z0::T504,b0::c0::i0::T284,b0::c0::d0::e0::n7::T6,b0::d3::T543,b0::g26::T640,c0::d0::e0::o2::T171,c0::d0::g0::q0::T230,c0::z2::T282]) (.node (179,[p0::T713,b0::c0::T499,b0::c0::d0::u29::T209,b0::c0::d0::f5::T203,b0::c0::d0::r5::T184,c0::d0::T622]) (.node (177,[x7::T661,h0::T737,x0::b0::T520,[b0,v0,c0,d0,e0,g0,a6],b0::e3::T436,b0::c0::f4::T344,b0::b1::T592,c0::g2::T540]) (.node (176,[h0::b0::T503,j0::b0::c0::T303,n1::T661,b0::c0::b11::T245,b0::c0::b1::T307,b0::c0::v4::T358,b0::c0::d0::k0::T149,b0::c0::d0::u5::T184,[b0,c0,d0,e0,g0,f0,o6],s2::T742,c0::k25::e0::T426,c0::d0::m0::T407,c0::k2::T292]) .nil .nil) (.node (178,[j0::z2::T559,p0::b0::c0::d0::e0::T19,n0::T669,x2::T661,b0::c0::i0::T330,b0::c0::j7::T274,b0::c0::z4::T332,b0::c0::d0::e0::T149,b0::m3::d0::e0::h16::T0,c3::d0::e0::T385,z0::T798,c0::d0::e0::f5::T131]) .nil .nil)) (.node (181,[b0::c0::r20::T245,y1::T776,z0::T756,c0::g25::T540,c0::d0::f6::T392]) (.node (180,[q7::T655,j0::c0::d0::y5::T85]) .nil .nil) (.node (182,[j0::T754,l2::T761,v1::d0::T640,[b0,c0,d0,e0,g0,f0,p13],s2::T776]) .nil .nil))) (.node (187,[b0::t0::T441,b0::t0::T480,b0::t4::T501,i4::T752,c0::q1::T559,d0::e0::g0::f0::w0::T84]) (.node (185,[x0::T665,x0::T692,v1::c0::T586,b0::t0::T450,[c0,d0,e0,g0,q0,w14,f0],T667,e12::T436]) (.node (184,[b0::a23::T583,b0::c0::e0::u4::T181,b0::d0::e0::s1::T169,c0::i3::T556,c0::d0::T400]) .nil .nil) (.node (186,[n1::o5::T436,a20::T701,l0::T745,b0::c0::g26::T366,b0::q4::T609,b0::m3::T531]) .nil .nil)) (.node (189,[x1::T669,j0::b0::T609,p0::b0::d0::e0::T221,x0::T718,l0::b0::d0::T390,n0::T698,n0::b0::d0::e0::g0::T68,v1::b0::T574,b0::s2::T506,b0::c0::q4::T316,b0::c0::d0::l5::T181,[b0,d0,e0,g0,w0,o3,k1],c0::d0::m0::g0::T230]) (.node (188,[j34::T741,c0::d7::d21::T245,c0::d0::e0::x23::T164,j0::T479]) .nil .nil) (.node (190,[l30::T661,[b0,c0,d0,e0,g0,f0,j32],b0::k0::T635,o4::T767,c0::i3::T540,c0::d0::e0::T426,T736]) .nil .nil))))
def R6_78 : CT := .node (175,[v2::T685,v2::T696,v6::c0::i0::T267,x2::T717,b0::c0::r32::T245,b0::c0::d0::l5::T180,b0::d0::e0::v5::T189,y1::T742,z0::T767]) S6_10 S6_11
def R6_79 : CT := .node (159,[x1::T661,j0::p0::T445,j0::c0::e0::l7::T195,h1::c0::d0::T413,y18::T768,x0::d0::T631,n2::T676,q18::T761,b0::r3::c0::T259,[b0,d0,e0,g0,w0,k1,e4],c0::d1::T632,[c0,d0,e0,j1,g0,q0,k1],c0::s0::T632,T694]) R6_77 R6_78
def S6_12 : CT := (.node (199,[b0::o5::T572,c0::i0::T282,c0::l4::T324]) (.node (195,[h0::T766,l0::T710,n0::T660,b0::l3::T572,b0::c0::d0::e0::T152,b0::c0::d0::e0::i13::T0,b0::y25::T572]) (.node (193,[b0::r23::T436,b0::c0::k0::T344,z0::T754,c0::k2::T344,c0::l4::T340]) (.node (192,[h0::T711,e19::T706,j0::b0::T491,p0::b0::c0::T267,l0::T687,n0::b0::c0::d0::e0::T5,b0::c0::v22::T245,[b0,c0,d0,e0,g0,o3,k1],b0::c0::n4::T344]) .nil .nil) (.node (194,[r2::T706,y21::T746,j0::i0::T559,[n1,c0,d0,e0,g0,y33,f0],d0::e0::g0::q0::T77]) .nil .nil)) (.node (197,[j0::n0::c0::T254,j0::T659,j0::T732,m21::T661,b0::t3::T449,b0::c0::d0::r5::T164,c0::d0::f1::e0::q0::T56]) (.node (196,[j0::c0::d0::e0::w6::T57,h1::T739,b0::c0::d0::z22::T85,b0::d0::q3::T352,o4::T756,c0::c2::d0::e0::T170,j0::T534]) .nil .nil) (.node (198,[j0::T683,j0::c0::d1::T282,j0::c0::d0::T312,j0::c0::T597,b36::T661,d2::T684,n0::T699,h2::T770,b0::l3::T436,b0::r0::c0::e0::T152,b0::T731,b0::c0::y25::T245,b0::c0::d0::k0::T101,c0::k2::T261]) .nil .nil))) (.node (203,[p0::T739,d2::T749,v1::T743,b0::c0::t19::T245,b0::c0::j7::T292,b0::c0::d0::m0::T137,b0::c0::T630,b0::y3::T527,c0::d0::f1::e0::T133,c0::d0::q5::T340]) (.node (201,[j0::c0::d0::l6::T85,v2::T707,c0::j6::T556,d0::T644]) (.node (200,[x1::T698,i25::h1::T436,q20::T664,v1::c0::T592,v1::b1::T572,b0::c0::y3::T305,b0::c0::d0::u5::T131,b0::c0::y4::T318,c0::d1::T552,c0::d0::s0::T337,c0::d0::e0::w2::T189,d0::q5::T633,d0::e0::T394]) .nil .nil) (.node (202,[b0::t0::T505,b0::z0::c0::T304,b0::o5::T436,[b0,r3,d0,e0,g0,f0,g32],b0::c0::c26::T245]) .nil .nil)) (.node (205,[x1::T679,p0::T685,p0::T696,b0::c0::d0::e0::s33::T0,[b0,c0,d0,e0,g0,k14,f0],v0::T745,c0::c25::T340,c0::d0::h5::T181]) (.node (204,[b0::d0::k0::T370,[c0,d0,e0,m0,g0,f0,o36],c0::k25::T363,T792]) .nil .nil) (.node (206,[l0::T702,l20::T689,n0::T677,q20::T728,h2::c0::T591,u18::T747,u18::T779,k19::T768,d1::k2::T528,d0::q5::T621]) .nil .nil))))
def S6_13 : CT := (.node (215,[j0::c0::d0::e0::T170,v1::T718,v1::T782,c0::d0::f1::e0::o2::T56]) (.node (211,[n0::d3::T569,b0::b6::T572,s2::T743]) (.node (209,[b0::l26::T436,b0::d0::f1::e0::g0::T73,r0::T765,z0::T738,i4::T744,i4::T747,i4::T779,c0::k2::T528,c0::d0::q5::T324]) (.node (208,[h2::T733,x2::T669,b0::c0::d0::e0::g29::T0]) .nil .nil) (.node (210,[[b0,c0,d0,f1,e0,h6,g0],[b0,c0,d0,e0,g0,y33,f0],b0::d0::e0::p6::T189,y1::T743,c0::q1::d0::e0::T167,c0::d0::e0::g0::q0::T50]) .nil .nil)) (.node (213,[h1::c0::y4::T340,g3::T656,b0::c0::b1::T330,b0::c0::d0::f1::T145,b0::c0::d0::e0::T143,b0::d1::T579,[b0,d0,e0,g0,f0,w0,c17],c0::d0::e0::T376]) (.node (212,[v1::d0::T639,[b0,c0,d0,f1,e0,g0,w3],[b0,c0,d0,e0,g0,y0,s6],r3::d0::T632,[c0,d0,e0,g0,q0,f0,y14]]) .nil .nil) (.node (214,[n0::T737,b0::v0::T517,b0::u22::T492,b0::c0::b6::T245,b0::d0::q3::T340,[b0,d0,e0,g0,f0,w0,w4]]) .nil .nil))) (.node (219,[b2::T717,h1::c0::y4::T324,b0::i22::T584,b0::c0::d0::r15::T85,b0::c0::l4::T362,c0::d0::e0::g0::q0::T51]) (.node (217,[b0::c0::d0::l4::T129,b0::T781,b0::f3::T577,c0::d0::e0::g0::q0::T56]) (.node (216,[o7::T648,j0::c0::d0::h5::T138,b0::c0::T579,c0::d0::e0::m0::T194,d0::e0::g0::q0::T232,d0::e0::m0::T140]) .nil .nil) (.node (218,[[h1,b0,d0,e0,g0,s6,w0],b0::c0::b1::T284,[b0,c0,d0,e0,f6,j1,g0],b0::c0::d0::e0::c14::T0,r0::T734,r3::d0::T620,c0::d0::e0::u0::T160]) .nil .nil)) (.node (221,[h1::T671,b0::d0::e0::g0::a2::T46,[c0,d0,e0,g0,q0,f0,z5]]) (.node (220,[h1::b0::c0::y4::T203,b0::c0::j7::T344,[b0,c0,d0,e0,g0,i6,d15],b0::T795,c0::i5::T514,c0::q1::T570]) .nil .nil) (.node (222,[b2::T661,h1::T752,[p0,b0,c0,d0,e0,q0,g6],x2::b0::c0::d0::e0::T5,b0::c0::d0::k12::T85,d0::e0::m0::T421]) .nil .nil))))
def R6_80 : CT := .node (207,[j0::r0::T465,c0::j6::T540,c0::d0::m0::T413,r0::T498]) S6_12 S6_13
def S6_14 : CT := (.node (231,[p0::T707,[b0,c0,d0,s0,e0,g0,r33],b0::c0::d0::e0::p24::T0,b0::d0::f1::T338,c0::z4::T584]) (.node (227,[b0::c0::d0::e0::y0::T30,i4::T758,[c0,d0,e0,m0,g0,f0,z5]]) (.node (225,[j0::T695,j0::c0::T502,l2::T768,b0::t4::T542,b0::c0::u14::T245,b0::c0::d0::l5::w13::T0,b0::T791,b0::d0::e0::u3::T203,c0::d0::e0::T391]) (.node (224,[u7::T661,x7::T660,h0::T719,b0::T773]) .nil .nil) (.node (226,[b0::w5::c0::T403,b0::c0::d0::e0::a17::T0,[b0,c0,d0,e0,g0,f0,e9],b0::c0::y4::T344,c0::d0::e0::m0::s34::T0]) .nil .nil)) (.node (229,[p0::T752,d2::T770,[b0,d0,e0,g0,w0,k1,e5],c0::k2::T583]) (.node (228,[y9::T648,j0::l0::T465,j0::T655,[j0,c0,e0,g0,f0,c1,i1],p0::T671]) .nil .nil) (.node (230,[l0::T765,b0::d3::d0::e0::T128,[c0,d0,e0,o2,g0,f0,y14],c0::T624]) .nil .nil))) (.node (235,[b0::c0::h28::T245,b0::c0::p4::T332,b0::c0::e0::a1::T177,c0::d0::e0::o2::T200,s2::T476,c0::d0::l5::T164]) (.node (233,[p1::T648,b0::w5::T572,b0::f3::T284]) (.node (232,[j0::c0::d0::e0::l7::T0,n0::T766,b0::c0::d0::t9::T85,f23::T752,c0::d0::e0::m0::m31::T0]) .nil .nil) (.node (234,[h1::T653,[b0,d0,e0,g0,w0,k1,y2],c0::d0::e0::i31::T164,c0::b1::T282]) .nil .nil)) (.node (237,[j0::c0::p21::T245,b0::d0::a29::T353,c0::d0::e0::o2::T195]) (.node (236,[x4::T724,h1::b0::c0::d0::e0::T30,b0::y22::T483,b0::z0::T483,b0::w5::T436,b0::c0::e0::l7::T166,c0::T617]) .nil .nil) (.node (238,[u9::T661,j0::b0::T589,j0::c0::d0::T341,b0::n3::T493,[b0,c0,d0,e0,g0,y0,i6],c0::q1::T556]) .nil .nil))))
def S6_15 : CT := (.node (247,[h0::T658,j0::v0::T465,h1::T664,b0::c0::g26::T362,b0::i22::T245]) (.node (243,[n1::c0::d0::e0::w27::T0,v1::d0::e0::g0::T235,b0::t3::T436,b0::c23::T494,b0::c0::d0::s10::T85,b0::d0::f1::e0::T153,c0::d0::e0::j1::T206,b0::T454]) (.node (241,[j0::p0::T485,p0::T653,z6::c0::d0::m0::T59,T790]) (.node (240,[[j0,c0,e0,g0,f0,o0,i2],b0::t3::T572,b0::r3::k0::T344,b0::c0::d0::a29::T85,c0::i0::T525]) .nil .nil) (.node (242,[j2::T689,p19::T661,j0::T506]) .nil .nil)) (.node (245,[c11::T717,b0::c0::d0::e0::n7::T70,[b0,c0,d0,e0,g0,s6,g1]]) (.node (244,[[v6,b0,c0,d0,e0,g0,l33],b0::d0::d23::T362,c3::i0::T540,c0::q1::T540]) .nil .nil) (.node (246,[v1::T783,b0::c0::n4::T358,b0::v4::T572,c0::m4::T569,c0::d0::e0::h5::T184,c0::d0::e0::j1::w2::T57,c0::d0::e0::h6::T181,c0::d0::e0::o20::T0]) .nil .nil))) (.node (251,[b0::c0::d0::e0::i23::T0,b0::d0::e0::j1::c4::T13,b0::d0::e0::h7::T169,c0::d0::e0::g0::q0::T63]) (.node (249,[h2::d0::T638,b0::z0::c0::d0::T145,[b0,c0,b1,d0,e0,g0,o6],b0::c0::v4::T245,b0::b6::i0::T260,b0::d3::T518,v0::T765]) (.node (248,[c11::T661,[b0,c0,d0,e0,g0,v10,f0],c0::z18::T533,j0::T473,[c0,d0,e0,g0,l21,f0],c0::T615]) .nil .nil) (.node (250,[[h0,n0,c0,d0,e0,g0,a6],h0::T657,b0::r0::T437]) .nil .nil)) (.node (253,[y1::T783,c0::T794,b0::d0::e0::f6::T10]) (.node (252,[b4::T690,h2::T780,b0::c0::d0::f29::T157,[b0,c0,d0,g0,f0,s30]]) .nil .nil) .nil)))
def R6_81 : CT := .node (239,[z10::T661,j0::c0::i5::T245,l0::T734,d2::T733,b0::c0::x15::T245]) S6_14 S6_15
def R6_82 : CT := .node (223,[z10::T652,h0::T697,b0::c0::d0::e0::q0::T26,b0::d0::e0::a17::T189,c0::d0::e0::m0::T200]) R6_80 R6_81
def R6_83 : CT := .node (191,[b0::t0::T591,c0::d0::e0::s1::T206,c0::d0::e0::g0::w6::T57,b0::f3::T307]) R6_79 R6_82
def R6_84 : CT := .node (127,[b0::c0::d0::j5::T151,b0::c0::d0::m0::T207,b0::i0::T586,c0::c2::T570,c0::d6::T556]) R6_76 R6_83
def S6_16 : CT := (.node (262,[j0::c0::d0::x29::T85,j0::c0::d0::e0::g0::T70,c0::d0::f1::T388]) (.node (258,[h0::T724,l2::T777,x34::T710,b0::e3::T518,b0::c0::b6::d0::e0::T5,b0::T737,v0::T734,j0::T522]) (.node (256,[j0::T716,[b0,c0,d0,e0,g0,f0,k15],b0::c0::e0::u4::T201]) (.node (255,[m21::T677,b0::u1::T572,b0::d3::T569,b0::i0::T567]) .nil .nil) (.node (257,[h0::T725,x0::b0::c0::d0::e0::T16,g3::T661,b0::c0::d0::e0::p6::T5,[b0,c0,d0,e0,g0,g34,f0],b0::d0::e0::c4::T171,c0::d0::e0::m0::T207]) .nil .nil)) (.node (260,[h0::T700,n0::T697]) (.node (259,[b0::c0::d0::e0::w27::T0]) .nil .nil) (.node (261,[p3::T717,n0::T719,b0::c0::d0::l5::T201]) .nil .nil))) (.node (266,[j0::c0::z2::T282,b0::c0::d0::e0::t29::T0,[c0,d0,j1,g0,f0,x5,f12]]) (.node (264,[p3::T661,j2::T673,n2::T714,b0::c0::d0::e0::q33::T0,b0::c0::d0::r5::i17::T0,c0::d0::e0::h5::T164,c0::d0::e0::m0::a12::T0,T682,T722,T757]) (.node (263,[g3::b0::T430,d34::T661,[b0,c0,d0,e0,g0,q0,s6],[c0,d0,e0,g0,f0,b21,i1]]) .nil .nil) (.node (265,[h0::T686,[b0,c0,d0,e0,g0,m11,f0],[b0,c0,d0,e0,g0,f0,a30],[c0,d0,e0,g0,k34,f0]]) .nil .nil)) (.node (268,[[j0,c0,d0,e0,g0,f0,n31],c19::d0::e0::T420,T721,c0::j27::T324]) (.node (267,[x0::T690,b0::z0::T553,c0::d0::u25::T340,[c0,d0,e0,g0,f0,u2,t10],n9::T572,c0::k25::T364]) .nil .nil) (.node (269,[t1::T767,f2::T776,m5::T724,u19::T661,b0::t0::T475,b0::c0::d0::e0::m0::T6,b0::c0::d0::e0::d16::T0,e12::T770]) .nil .nil))))
def S6_17 : CT := (.node (278,[j0::c0::d0::e0::T204,j0::d1::T528,b0::c0::m35::T245,b0::d0::e0::u3::T157,h19::T763,c0::k25::T556,b0::T501,d0::e0::T424]) (.node (274,[[b0,c0,d0,e0,g0,f0,n33]]) (.node (272,[x3::T648,i11::T661,b0::c0::d1::T291,[b0,c0,d7,d0,e0,g0,r33],[b0,c0,d0,e0,g0,i6,b13],z19::T744]) (.node (271,[x1::T697,c19::c0::T576,b0::c0::o22::T245,[b0,c0,d0,e0,g0,f0,v33],[b0,c0,d0,e0,g0,i6,g1],b0::c0::d0::h5::T203,b1::m3::T556,T755]) .nil .nil) (.node (273,[b0::T799,j0::c0::T370]) .nil .nil)) (.node (276,[j0::z6::T436,l2::T767,b0::c0::m4::T344,b0::T766,j0::T591]) (.node (275,[t1::T756,j0::v6::T436,c0::b1::T525,b0::r3::T332,b0::a23::T245]) .nil .nil) (.node (277,[i19::T716,b0::u24::T436,b0::c0::d0::e0::b12::T0,[b0,c0,d0,e0,g0,f0,r33],b0::q4::T576,b1::m3::T540,c0::d0::h5::T201]) .nil .nil))) (.node (282,[j14::T661,j0::c0::i0::T282,l2::T756,b0::c0::d0::k0::T183,t4::T741,c0::c2::T583,c0::k2::T549,c0::d0::e0::g0::t31::T62]) (.node (280,[[n1,c0,d0,e0,g0,f0,z30],[b0,c0,d0,e0,g0,f0,g18],b0::c0::y4::T358,h3::T767,c3::T792,c0::m4::d0::s22::T85]) (.node (279,[p3::T672,b0::m29::T485,b0::c0::d0::y5::T97,i4::T750,c0::d0::e0::q0::T239,T772]) .nil .nil) (.node (281,[j0::c0::T528,j0::c0::e0::j1::T195,[b0,c0,d0,e0,g0,y34,f0],[b0,d0,e0,g0,f0,x5,w0],h0::T465,T785]) .nil .nil)) (.node (284,[n0::T658,b0::c0::d0::T301,b0::c0::d0::e0::n7::T59,[b0,c0,d0,e0,g0,t6,g1],b0::c0::d0::e0::T183,b0::f3::T524,b0::f3::T530,b0::f3::T572,b0::d3::T519,[b0,d0,e0,l7,g0,n24,f0],c0::i0::T552,c0::k25::T540]) (.node (283,[j0::p0::T467,p19::T698,n2::T750,d2::T780,t2::T686,b0::w5::T432,[b0,c0,d0,e0,g0,q0,t31],[b0,c0,d0,e0,g0,f0,f14],c0::d5::T556,d1::T801,d0::s0::T633]) .nil .nil) (.node (285,[[b0,c0,d0,e0,g0,c7,i6],c0::d0::e0::m0::T239]) .nil .nil))))
def R6_85 : CT := .node (270,[x0::T759,b0::T723,b0::o14::T436,i4::c0::T619,a22::T767,c0::d0::e0::T374,n9::T436,j0::T450,c0::d0::h5::T185]) S6_16 S6_17
def S6_18 : CT := (.node (294,[n0::T725,u19::T781,b0::c0::d1::T256,b0::x22::T524,c0::f1::T617]) (.node (290,[b4::T661,b0::s23::T436,b0::c0::v21::T245,[b0,c0,d0,e0,g0,a6,k1],c0::d0::e0::b7::q0::T40,c0::d0::e0::w2::T181,T678]) (.node (288,[j0::c0::d0::h5::T181,n1::c0::d0::T303,b0::p17::T436,[b0,c0,d0,e0,g0,f0,n13],c0::d0::T643,c0::f1::T624]) (.node (287,[b4::T717,h0::n0::T517,j0::c0::s4::T245,j0::T792,z1::T742,v6::b0::T456,n0::T657,b0::c0::T508,b0::c0::m8::T245,[b0,c0,d0,e0,g0,f0,x30],i4::T778]) .nil .nil) (.node (289,[n19::T661,n1::T654,x0::c0::d0::e0::T219,g3::T773,[b0,c0,d0,e0,m0,g0,t31],b0::c0::T557,b0::y3::T546,[b0,d0,e0,g0,w0,w3,c1],v0::c0::d0::e0::T165,r0::c0::s0::T340,t0::c0::d0::u0::T164,c0::d5::T540,d1::T798,d0::s0::T621,d0::e0::v11::T390,b0::T496,b0::d0::e0::c4::T13,[b0,d0,e0,g0,y0,m6],s2::T483]) .nil .nil)) (.node (292,[f2::T712,[b0,c0,d0,e0,g0,o6,k1],r0::d0::s0::T340,r0::T801,z0::c0::d0::T402,[c0,b1,d0,e0,g0,q0,c1],c0::d1::T540,c0::d1::d0::e0::T220,c0::m4::T565,c0::d0::T605,c0::d0::e0::v11::T131,c0::T798]) (.node (291,[n1::T729,x2::T719,[b0,c0,d0,e0,g0,o34,f0],[b0,c0,d0,e0,g0,f0,f16],b0::c0::e0::s26::T0]) .nil .nil) (.node (293,[b0::r0::T508,i4::T742]) .nil .nil))) (.node (298,[l11::T653,j0::d0::e0::T423,r0::d0::T605,r0::T798,z0::T792,i4::c0::d0::T334,c0::b1::d0::e0::m0::T12,c0::d1::d0::e0::m0::T31,b0::d0::q3::T149]) (.node (296,[[b0,c0,d0,e0,a1,g0,x32],[b0,c0,d0,e0,g0,f0,z30]]) (.node (295,[h1::T714,x0::c0::d0::e0::m0::T27,n0::T724,b0::c0::j7::d0::a1::T59,b0::c0::T541,b0::c0::d0::v5::T151,v0::c0::d0::T325,r0::T767,r0::c0::T605,t0::c0::d0::T385,c3::T760,b0::d0::y5::T100,T435]) .nil .nil) (.node (297,[n0::T700,b0::c0::T504,c0::d0::e0::o2::y8::T0]) .nil .nil)) (.node (300,[s14::T661]) (.node (299,[i4::T776]) .nil .nil) (.node (301,[j0::t4::T436,j0::T784,b0::t3::T457,b0::a22::T531,b0::c0::d0::f1::T108,[b0,c0,d0,e0,g0,m6,l17],b0::d0::f4::T353,r0::T756,c0::d0::e0::g0::t6::T62,d0::e0::u0::T412,d3::T556]) .nil .nil))))
def S6_19 : CT := (.node (310,[x0::c0::d0::r5::T164,[v1,d0,e0,g0,f0,a6,w0],r0::d0::e0::u0::T164,c0::d0::e0::T385]) (.node (306,[b2::T766,b0::c0::d0::x19::T85,b0::c0::d0::e0::n36::T0,c0::f1::T615]) (.node (304,[n1::T748,p0::b0::c0::l4::T107,l2::b0::T491,v1::d3::T572,b0::t0::T572,b0::a3::T530,b0::a3::T572,b0::c0::d0::T303,c0::d1::T539,c0::d0::s0::T323,c0::d0::e0::o2::T189,c0::d0::e0::u0::T164,c0::d0::e0::j1::T186,[c0,d0,g0,f0,x5,f12]]) (.node (303,[x9::T661,b0::a26::T436,b0::c0::s16::T245,y1::T759,c0::c31::T512,[c0,d0,e0,g0,q0,f0,h12],b0::c0::n27::T85]) .nil .nil) (.node (305,[b4::T672,p3::T698,x3::T688,x1::T725,h0::T681,x0::T661,b0::c0::e0::g0::c5::T59,b0::q4::T627,b0::m3::T546,c0::d0::f1::m0::T169]) .nil .nil)) (.node (308,[l0::T693,b0::c0::q4::T332,b0::o19::T572,b0::d0::u0::T423,c0::d0::o1::T324]) (.node (307,[x3::b0::c0::d0::e0::T25,p1::T739,h0::c0::m1::T245,v1::c0::T517,[b0,t3,c0,d0,e0,g0,k6],b0::v0::t0::T260,b0::h3::c0::T304,b0::r0::c0::T303,b0::T729,b0::a3::T436,[b0,c0,d0,e0,g0,a34,f0],c0::d0::a1::T426,d0::e0::m0::T396,d3::T540]) .nil .nil) (.node (309,[b0::q16::T436,b0::e0::a1::T415,[c0,d0,e0,m0,g0,f0,h12]]) .nil .nil))) (.node (314,[h1::T750,l0::T708,[b0,c0,d0,r5,g0,f0,o17],h3::T738,c0::d0::y5::T131]) (.node (312,[b0::c0::d0::e0::h16::T0,[b0,c0,d0,e0,g0,c16,f0],b0::c0::T626,z3::T767]) (.node (311,[x0::b0::T430,b0::c0::o19::T245,[b0,c0,d0,e0,g0,f0,e13],b0::c0::T601,b0::d0::e0::c4::T195]) .nil .nil) (.node (313,[x1::T686,l0::T801,v1::c0::T567,[b0,c0,d0,e0,g0,g6,f14],r0::T754,t0::T731]) .nil .nil)) (.node (316,[a0::T715,j0::c0::d0::j1::T183,x0::c0::d0::m0::T137,l0::T767,b0::c0::w7::T245,b0::c0::d0::e0::k16::T0,b0::d0::n4::T353,r0::c0::d0::n5::T131,r0::d0::e0::T385,c0::d0::e0::j1::a10::T0,j0::T638,b0::d0::l6::T100,T715,T720]) (.node (315,[j0::p2::T436,d2::T786,z3::c0::f19::T245,[c0,d0,e0,m0,g0,w34,f0],b0::T603,b0::r4::T343]) .nil .nil) (.node (317,[j0::c0::b1::T282,w19::c0::T527,x0::b0::T590,b0::r0::T601,b0::e23::T581,b0::c0::f3::T255,b0::c0::d0::e0::a1::T11,b0::c0::d0::T386,b0::y3::d0::q15::T85,b0::d0::T609,k2::T572]) .nil .nil))))
def R6_86 : CT := .node (302,[j0::T760,p0::T714,x0::T717,n0::T686,b0::c0::n15::T245,b0::f3::T543,b0::d0::e0::h6::x23::T0,c0::k23::T556,c0::d0::o1::T340,c0::d0::e0::i28::T195]) S6_18 S6_19
def R6_87 : CT := .node (286,[b0::z0::T434,b0::c0::d0::e0::m18::T0,[b0,c0,d0,e0,g0,f0,l17],[b0,d0,f1,e0,g0,y0,w0],h3::T756,c0::d1::T556,c0::d0::s0::T340,c0::T801]) R6_85 R6_86
def S6_20 : CT := (.node (326,[x0::b0::r0::T258,b0::e23::T587]) (.node (322,[h0::T745,h0::c0::T551,h1::b0::T458,l0::T756,b0::r0::c0::T304,b0::t0::T448,b0::t0::c0::d0::n5::T0,b0::t0::T543,b0::a3::T543,b0::j3::T436,b0::z0::T493,b0::c0::d0::f1::e0::T7,b0::c0::d0::e0::l29::T0,[b0,c0,d0,e0,g0,f0,i9],b5::T765,c0::d0::e0::o2::T138,[b0,c0,d0,e0,s6,i1],[b0,c0,d0,e0,g1,m7]]) (.node (320,[x0::T672,l0::c0::d0::k0::T131,b0::a3::T532,b0::c0::i5::d0::T155,b0::c0::f28::T245,[b0,c0,d6,d0,e0,g0,i2],b0::c0::d1::T281,b0::c0::x6::d0::e0::T36,b0::T748,b0::c0::T628,b0::c0::j1::g0::c5::T41,b0::d0::e0::h34::T189,[b0,d0,e0,g0,f0,w0,z16],b0::d0::q3::T101,T746]) (.node (319,[h1::b0::d0::e0::T236,z6::T793,l0::T798,h2::T744,h2::T747,h2::T779,b0::j3::T530,b0::j3::T572,b0::z0::T627,b0::o5::T474,b0::c0::d0::T304,b0::d0::f1::e0::g0::T69,b0::d0::q5::T357,[b0,d0,e0,g0,f0,w0,i9],c0::b1::T552,T650]) .nil .nil) (.node (321,[p0::T750,b0::a14::T436,b0::c0::d0::e0::g0::T23,[c0,d0,m0,g0,f0,i1,a4]]) .nil .nil)) (.node (324,[b0::c0::d0::h5::T157,c0::r19::T519,c0::d0::u5::T340]) (.node (323,[e24::T661,b0::c0::d0::e0::h34::T0,[b0,c0,d0,e0,g0,f0,z16],b0::d0::T628]) .nil .nil) (.node (325,[j0::c0::d0::T315,h2::c0::b1::T262]) .nil .nil))) (.node (330,[b0::c0::m4::T358,b0::c0::d0::e0::p36::T0,b0::c0::l4::e0::c14::T0,c0::d0::f1::f6::T131,c0::d0::u5::T324,T536]) (.node (328,[j0::c0::d0::e0::T122,d2::T752,v1::T717,h2::T728,b0::c0::d0::f1::T120,b0::d0::f1::e0::u3::T10,i4::T743]) (.node (327,[[b0,c0,r4,e0,g0,f0,l17],b0::d3::T581,c0::d7::T556,c0::d0::e0::r5::T164]) .nil .nil) (.node (329,[j0::n3::T495,[s2,c0,d0,e0,g0,f0,p13],r0::T738]) .nil .nil)) (.node (332,[j0::c0::g5::T245,b0::s5::d0::u0::T169,b0::y3::T559,v0::T801,c0::b1::e0::g0::q0::T51,c0::m4::T582,c0::d0::f1::g0::q0::T42,c0::d0::e0::j1::q0::T57,c0::d0::e0::h6::T202]) (.node (331,[b4::T698,h0::T710,[n0,b0,c0,d0,e0,g0,a6],v1::T661,b0::d0::k5::T353]) .nil .nil) (.node (333,[j0::j30::T436,a19::T715,m5::T745,b0::v0::T508,[b0,c0,d0,e0,g0,w4,k1],c0::d7::T540,c0::d0::T604,c0::d0::e0::m0::T137]) .nil .nil))))
def S6_21 : CT := (.node (342,[e19::T661,j0::c0::z4::T245,r1::T742,b0::c0::g5::T290,b0::c0::T516,r3::T756,c0::d0::T645,c0::d0::e0::T186]) (.node (338,[h1::b0::T575,g3::T711,v6::b0::c0::T267,b0::T725,b0::c0::d0::e0::T118,b0::c0::d0::v5::T169,v0::T798,c0::b1::e0::T391,c0::d0::f1::m0::T184,c0::d0::e0::f6::T187,c0::d0::e0::m0::j1::T57,[b0,d0,e0,g0,s6,e17]]) (.node (336,[l2::b0::T468,b0::s2::T572,b0::t22::T533,r3::T767]) (.node (335,[x0::T669,b0::y1::T572,b0::c0::d0::k0::T98,v0::T767,c0::c2::T549,c0::d0::e0::g0::q0::T82,j0::T500]) .nil .nil) (.node (337,[l1::T650,h2::T758,u18::T782,b0::t0::T445,b0::j3::T543,b0::c29::T528,b0::o4::T493,b0::c0::d0::e0::n5::T0,b0::s4::T528,b0::d0::f1::e0::T165]) .nil .nil)) (.node (340,[[b0,c0,x6,d0,e0,g0,n33],[b0,c0,d0,e0,g0,f0,v32],b0::d0::e0::g0::y0::T48]) (.node (339,[z6::b0::c0::T267,m5::T687,b0::T724,b0::c0::d0::e0::o30::T0,b0::b3::T572,c0::d0::r4::T324,c0::d0::f1::T364]) .nil .nil) (.node (341,[r2::T717,h1::T706,b0::c0::d0::e0::w17::T0,v0::T756,c0::d0::e0::m0::T217,b0::y3::T257]) .nil .nil))) (.node (346,[x3::T739,p0::b0::c0::d0::l5::T20,x0::T698,t2::T687]) (.node (344,[r2::T661,b0::y1::T430,b0::j7::T572,T666]) (.node (343,[x0::b0::r4::T353,b0::c0::d0::f24::T85,b0::c0::d0::c4::T183,b0::d0::f1::T325,b0::d0::e0::z23::T151,b0::T573]) .nil .nil) (.node (345,[f2::h0::T436,b0::c0::d0::e0::o8::T0,c0::d0::m0::s1::T203]) .nil .nil)) (.node (348,[p0::T706,b0::r0::T516,b0::t0::T486,b0::c0::c25::T347,b0::c0::d0::g33::T85,b0::c0::d0::e0::l36::T0,b0::m3::T559]) (.node (347,[n9::q4::T572,a25::T661,h1::T689,b0::c0::d1::T305,b0::c0::j7::T245,b0::c0::y4::T310,b0::c0::y4::T353,c0::d0::f1::T384,c0::d0::e0::g0::q0::T45]) .nil .nil) (.node (349,[l0::T659]) .nil .nil))))
def R6_88 : CT := .node (334,[l0::T754,u18::d0::T639,b0::z3::T601,[b0,c0,d0,f1,e0,g0,e6],b0::c0::d0::k5::T85,b0::c0::d0::e0::l13::T0,b0::c0::d0::r5::T203,b0::d0::e0::n5::T189]) S6_20 S6_21
def S6_22 : CT := (.node (358,[b0::p26::T436,[b0,c0,d0,e0,g0,f0,x10],b0::c0::d0::j5::T203,[b0,c0,d0,g0,f0,x5,m16],b0::c0::e0::j1::T166,b0::c0::g0::c5::T41]) (.node (354,[j0::T763,p0::T689,b0::t3::T478,b0::t0::T432,b0::d0::e0::o26::T189,c0::z2::T556,j0::T475,T764,[c0,d0,e0,g0,f0,b21]]) (.node (352,[x0::b0::r0::T309,x0::T660,b0::s0::e0::g0::y0::T31]) (.node (351,[j0::c0::d0::e0::r6::T0,j0::d0::e0::j1::T189,x0::T679,b0::d0::q3::T363,c0::d0::e0::j5::T164]) .nil .nil) (.node (353,[f2::b0::T495,n9::T648,j0::c0::d0::h5::T185,p0::l2::T485,b0::y1::T448,b0::j23::T436,b0::w5::T474,b0::c0::j7::T272,b0::c0::u12::T245,b0::c0::T527,v0::T754,c0::d0::e0::m0::T188]) .nil .nil)) (.node (356,[j0::c0::d0::T314,d2::z0::T474,b0::r0::T483,b0::c0::d0::h29::T189,b0::c0::d26::T336,d4::T756,c0::d0::f1::m0::T164]) (.node (355,[p19::T654,b0::m9::T436,b0::c0::e0::r6::T166,b0::d0::f1::e0::o2::T10,b0::e0::j1::g0::c5::T46,c0::d0::e0::T383]) .nil .nil) (.node (357,[h1::T712,h2::c0::d0::u5::T85,b0::c0::d0::e0::o26::T0,c3::T785,c0::d0::e0::f6::m0::T7,c0::d0::e0::j5::T131]) .nil .nil))) (.node (362,[j0::r0::T440,b0::c0::e0::p6::T146,c0::d0::e0::w2::T201,c0::d0::e0::g0::a7::T40,c0::d0::e0::g0::q0::T39,T684]) (.node (360,[j0::c0::d0::h5::T201,b0::c0::u26::T245,b0::c0::d0::e0::r11::T0,[b0,c0,d0,e0,g0,y0,q6],b0::c0::d0::e0::c7::T59,b0::f3::d0::e0::T180,g4::T767,c0::z2::T540]) (.node (359,[h1::c0::d0::T426,d2::T728,n0::T745,b0::r3::T626,b0::a23::T560,b0::T597]) .nil .nil) (.node (361,[x0::b0::c0::r4::T98,b0::c0::r4::T316,[b0,c0,d0,e0,g0,l33]]) .nil .nil)) (.node (364,[h0::T649,j0::T785,p0::T712,b0::c0::k35::T245,[c0,d0,e0,g0,q0,q14,f0],c0::d0::e0::g0::q0::T44]) (.node (363,[x0::T677,b0::l26::T467,b0::c0::d0::e0::m17::T0,b0::c0::T589,b0::e0::a1::T421]) .nil .nil) (.node (365,[n0::T775,h2::c0::b1::T358,b0::t0::T457,b0::c0::o23::T245,b0::c0::y10::T245,b0::c0::y4::T327,b0::y3::T570,c0::d0::e0::g0::e1::T62]) .nil .nil))))
def S6_23 : CT := (.node (374,[r2::T669,b0::c0::d0::e0::q23::T0,b0::c0::d0::e0::g7::T59,b0::f3::T569,b0::d0::f1::T326,c0::d0::f1::o2::T131,[c0,d0,e0,g0,t6,f0,b21],[c0,d0,e0,g0,f0,i1,z9],c0::d0::m0::a1::T207,b0::d0::e0::T136]) (.node (370,[b0::c0::d0::T302,c0::i0::T556,c0::d0::e0::m0::T187,c2::T572]) (.node (368,[j0::c0::d0::e0::T145,h1::s2::T447,v6::b0::i0::T270,d2::T758,n0::T710,h2::T727,h2::c0::d0::T373,b0::c0::d0::e0::T117,b0::f3::T518,c0::d0::e0::m0::T180,T663]) (.node (367,[b0::r3::T531,c0::d0::e0::m0::T154,i0::T801,[d0,e0,m0,g0,f0,q2,w0]]) .nil .nil) (.node (369,[f2::T703,j0::c0::T550,h1::T673]) .nil .nil)) (.node (372,[j0::b0::T496,b0::z0::T501,[b0,c0,d0,e0,g0,f0,g30],b0::c0::d0::l5::c14::T0,d0::e0::g20::T189]) (.node (371,[x3::T671,h1::T665,h1::T692,b0::c0::d0::v5::T184,[b0,c0,d0,g0,f0,q2,i1],i4::T783]) .nil .nil) (.node (373,[j8::T661,j0::c0::d0::e0::T182,b0::l23::T436,b0::r22::T436,i0::T798,d0::e0::g0::q0::T228,[b0,d0,e0,g0,g6,z13],i4::T491,T741]) .nil .nil))) (.node (378,[v6::b0::c0::h27::T85,b0::t11::T436,b0::c0::l14::T245,b0::c0::d0::k0::T113,b0::d1::T553,b0::d0::s0::T338,b0::d0::e0::h7::T224,b0::d0::e0::c4::T189,c0::k2::T533,d0::e0::m0::e2::T189]) (.node (376,[p0::T673,y19::T661,b0::b23::T524,r0::i0::T556,c0::q1::d0::e10::T85,c0::i0::T540,c0::d0::e0::g0::q0::T40]) (.node (375,[h0::T734,h1::T718,z0::T785,c0::q1::T583,c0::d0::e0::e2::T164,c0::d0::e0::g20::T0]) .nil .nil) (.node (377,[j0::c0::f1::T358,l0::T695,b0::i3::T559]) .nil .nil)) (.node (380,[l1::T684,j0::l0::T489,l0::T655,[b0,c0,d0,f1,e0,g1,m7],b0::c0::d0::y5::T114,[b0,c0,d0,e0,g0,d35,f0],[b0,d0,e0,c4,g0,u15,f0]]) (.node (379,[b0::y1::T486,b0::c0::T521,d0::e0::m0::g0::T228,T769]) .nil .nil) .nil)))
def R6_89 : CT := .node (366,[h0::T765,j0::d0::e0::h7::T189,b0::c0::e0::T405,b0::d0::e0::g0::y0::T74,g4::T756]) S6_22 S6_23
def R6_90 : CT := .node (350,[n9::T651,n9::c0::T520,l20::T661,d2::T744,d2::T747,d2::T779,b0::c0::v27::T245,b0::c0::d0::k0::T95,b0::c0::d0::e0::a7::T59,b0::d0::y4::T353,d4::T767,c0::d0::f1::o2::T184,c0::d0::e0::f6::T181]) R6_88 R6_89
def R6_91 : CT := .node (318,[z3::T756,c0::m4::T581,n0::T465]) R6_87 R6_90
def S6_24 : CT := (.node (389,[x0::T766,b0::c0::d0::r10::T85,b0::c0::d0::v5::T164,b0::y3::T540,T651,c0::j21::T245]) (.node (385,[b0::c0::e26::T245,b0::c0::d0::u29::T85,b0::m1::T572,c0::z4::T600]) (.node (383,[j2::T717,b0::i4::T495,b0::y3::T556,c0::d0::g0::f0::g1::T84]) (.node (382,[p0::T718,b0::c0::d0::b30::T89,b0::c0::d0::e2::T203,r0::i0::T540,c0::d0::e0::m0::T181]) .nil .nil) (.node (384,[j0::c0::d0::e0::b7::T0,c11::T658,d0::e0::g0::q0::T238]) .nil .nil)) (.node (387,[c11::T657,b0::r0::T553,b0::c0::d0::r5::T157,c0::d0::e0::g0::q0::T64,c0::d0::h5::T388]) (.node (386,[j2::T661,c0::d0::e0::g0::l21::T51,T668,T704]) .nil .nil) (.node (388,[p9::T661,b0::a3::T518,b0::g4::T491,b0::c0::m1::T245,b0::c0::d0::e0::x28::T0,b0::c0::d0::e0::m33::T0,c0::i0::T539]) .nil .nil))) (.node (393,[x0::b0::r3::T309,v1::T800,[b0,c0,d0,e0,g0,g1,q6],c0::d0::e0::m0::T208,b0::e0::g0::c5::T46]) (.node (391,[b0::c0::b1::T291,b0::c0::d0::e0::T139,z19::T743,t0::T766]) (.node (390,[v13::T661,[b0,c0,d0,g0,f0,c1,s30],d0::e0::m0::T425,d0::e0::j1::w2::T161,c0::d0::r5::T141]) .nil .nil) (.node (392,[a0::T648,j2::j0::T464,b0::t3::T492,b2::T465,j0::T431,T648]) .nil .nil)) (.node (395,[b0::c0::d0::m0::T149,[b0,c0,l4,e0,g0,f0,f14]]) (.node (394,[b0::b5::c0::T291,b0::c0::d21::T245,b0::c0::d0::e0::f6::T12,b5::T726,c0::d0::k5::m0::T181,c0::d0::e0::o2::T181,c0::d0::e0::g0::x14::T20,T691]) .nil .nil) (.node (396,[a0::T701,p19::x0::T486,[v1,c0,d0,e0,g0,g34,f0],b0::v0::T483,[b0,c0,d0,e0,g0,f0,m16],[b0,c0,d0,e0,g0,f0,s15],b0::d0::e0::u0::T161,[c0,d0,e0,g0,q0,f0,k6],b0::c0::d0::k30::T0,T701]) .nil .nil))))
def S6_25 : CT := (.node (405,[b0::c0::d0::e0::a28::T0,b0::c0::T576,b0::m3::T540,m25::T765,v3::T756,c0::b1::T556]) (.node (401,[j0::n0::T465,b0::c0::d0::a1::T183,c0::d0::e0::h5::T203]) (.node (399,[j0::T715,j0::c0::d0::T299,j0::c0::T566,d2::T727,b0::c0::g17::T245,b0::c0::f3::T307,b0::m3::T556,b0::d0::e0::g0::g1::T74,v3::T767]) (.node (398,[b0::c0::e0::g0::e1::T52,c0::d1::k2::T344,c0::x6::T556,c0::d0::T407]) .nil .nil) (.node (400,[b0::r30::T436,[b0,c0,d0,e0,g0,s6,i1],[b0,c0,d0,e0,g0,x5,k1],[b0,c0,d0,e0,g0,g1,m7],b0::m4::T572,b0::d0::e0::u3::T171,b0::d0::e0::h6::T189]) .nil .nil)) (.node (403,[j0::T746,j0::c0::T636,x0::b0::T586,g3::T725,n0::T765,h2::T742,b0::j3::T518,b0::c0::d1::T265,b0::T745,b0::c0::d0::e0::j1::T19,b0::c0::T551,b0::f3::T519,a22::d0::e0::g0::q0::T36,c0::d1::k2::T261]) (.node (402,[j0::n3::T436,b0::c0::d0::z29::T85,b0::f3::d0::T307,b0::T797,b0::d0::e0::T420,c0::b1::d0::e0::q0::T29,[c0,d0,e0,m0,g0,f0,k6],c0::d0::e0::g0::q0::T77,b1::T801]) .nil .nil) (.node (404,[q9::T661,j0::c0::T534,b0::d0::q3::T336,i4::T788,c0::x6::T540,c0::k2::T560,c0::d0::l4::T340,c0::d0::k0::T339]) .nil .nil))) (.node (409,[h2::T776,b0::c0::k4::T358,b0::c0::d0::e0::y29::T0,b0::T775,b0::c0::d0::w2::T183,[b0,d0,e0,g0,w0,c1,i2],c0::d1::T599,c0::d0::s0::T388,c0::d0::T644,l19::T436]) (.node (407,[l1::T651,h0::T662,e24::T766,c0::d0::m0::T426,j0::T448,T709]) (.node (406,[z1::T656,b0::r0::T434,b0::d0::e0::g0::f0::T67,c0::g5::T512,c0::d0::e0::k3::T164,c0::d0::e0::z14::T164]) .nil .nil) (.node (408,[l0::T716,b0::c0::k31::T245,[b0,c0,d0,e0,g0,f0,k13],b5::T767,c0::d0::e0::T394,c0::d0::e0::g0::q0::T35,b1::T798,j0::T461]) .nil .nil)) (.node (411,[b0::r0::T576,[b0,c0,d0,e0,g0,q0,q6],c0::b1::T540]) (.node (410,[s9::T661,l1::T648,p3::T725,b0::z0::T542,b0::f3::d0::e0::w13::T0,c0::d0::l4::T324,c0::d0::s22::T340,j0::T452]) .nil .nil) (.node (412,[j0::c0::d0::e0::T175,n0::b0::d3::d0::e0::T5,n0::T734,v1::T711,b0::c0::l16::T245,c0::d0::e0::m0::T156,c0::T293]) .nil .nil))))
def R6_92 : CT := .node (397,[j0::b0::c0::e0::T196,b0::c0::d0::f25::T85,q11::T734,c0::d0::m0::j1::T203]) S6_24 S6_25
def S6_26 : CT := (.node (421,[b0::c0::d0::p5::T203,[c0,d0,e0,g0,f0,z5,u2]]) (.node (417,[x0::T697,b0::c0::d0::v24::T85,b0::c0::d0::e0::m0::T11,b0::d0::T634,c0::d0::e0::g0::q0::T55]) (.node (415,[b0::c0::d0::n7::T183,c0::k25::T583]) (.node (414,[b5::T756,z0::T746,c0::d0::e0::p5::T164,d0::e0::g0::q0::T233]) .nil .nil) (.node (416,[k9::T661,j2::T669,v6::b0::c0::d0::i30::T0,b0::j18::T436,b0::d0::e0::T419,c0::c25::T556]) .nil .nil)) (.node (419,[b0::t0::T485,b0::c0::d0::e0::n10::T0,[b0,c0,d0,e0,g0,f0,q30],[c0,d0,e0,g0,f0,c1,u2],d0::e0::g0::q0::m2::T46,c0::T613]) (.node (418,[j0::c0::d0::T406,x0::T719,b0::t0::T478,r0::T792]) .nil .nil) (.node (420,[b0::p22::T436,b0::t0::T592,b0::c0::d0::f1::T123,[b0,c0,d0,e0,g0,t31,i1],c0::d0::e0::p5::T131,d0::e0::m0::T422,y1::T559,f3::T556]) .nil .nil))) (.node (425,[b0::c0::z27::T245,b0::c0::f32::T245,b0::c0::d0::e0::T150,T688]) (.node (423,[f2::T717,n1::T761,b0::d0::T622,c0::b1::T539,c0::d0::e0::m0::T199]) (.node (422,[j0::c0::T554,q10::T661,b0::c0::d0::e0::c30::T0,b0::c0::d0::e0::o33::T0,c0::d0::e0::g0::q0::T36,j0::T445,b0::d0::r5::T189]) .nil .nil) (.node (424,[b0::d0::e0::j1::c4::T57,b0::d0::e0::n6::T189,c0::d0::e0::m0::T140]) .nil .nil)) (.node (427,[b0::v0::T553,b0::h3::T493,[b0,c0,d0,e0,j1,g7,f0],b0::c0::d0::e0::n6::T0,c0::d0::m0::u0::T151]) (.node (426,[f2::T661,h0::T753,[b0,c0,d0,e0,g0,i6,i1],T674,f3::T540]) .nil .nil) (.node (428,[l1::j0::T452,c0::q1::T549,c0::d0::e0::m0::T174,d0::e0::w2::T161]) .nil .nil))))
def S6_27 : CT := (.node (437,[j0::T764,b0::c0::y4::T351]) (.node (433,[[b0,c0,d0,e0,g0,f0,f33],b0::d0::k0::T371,j0::T486]) (.node (431,[b0::c0::i0::T305,c0::c2::T533,l2::T495,b0::r0::T289]) (.node (430,[x4::T767,v2::T690,b0::c0::d0::o28::T157,b0::c0::d0::m0::T143,b0::c0::l25::T336]) .nil .nil) (.node (432,[b0::c0::x6::k0::T112,b0::c0::d0::z29::T95,b0::c0::l4::T316,b0::d0::f1::e0::T136,b0::d0::e0::x23::T164,d0::T647]) .nil .nil)) (.node (435,[b0::c0::d0::e0::n16::T0,c0::m4::T563,j0::c0::T373,T793]) (.node (434,[d2::T742,b0::b6::T517]) .nil .nil) (.node (436,[b4::T725,x4::T756,b0::T751,[b0,c0,d0,e0,g0,f0,f31],b0::d0::T627,b0::d0::e0::g0::t6::T78,c0::q1::T562]) .nil .nil))) (.node (441,[x0::T658,b0::c0::f3::T284,c0::d0::T624,[c0,d0,e0,g0,q0,w8,f0]]) (.node (439,[l0::T792,d2::c0::d0::T334,b0::r0::s0::T332,b0::r0::T627,b0::w23::T436,b0::j3::T548,b0::c0::j7::d0::e0::T63,[b0,c0,d0,e0,p6,g0,w4],b0::T761,j0::T432]) (.node (438,[h0::c0::d0::e0::g0::T19,j0::c0::d6::T245,w18::T713,x4::T670,x4::T705,n0::c0::k4::T245,h2::T743,b0::d0::q5::T326,y18::T436]) .nil .nil) (.node (440,[d2::T776,b0::c0::d0::r5::T8,[c0,d0,e0,g0,f0,y14]]) .nil .nil)) (.node (443,[v1::t0::T572]) (.node (442,[f2::T680,j0::b0::T597,j0::v0::T479,b0::r0::T493,b0::h23::T436,b0::d3::d0::k12::T85,e25::T754,s19::T436,T713,c0::m20::T245]) .nil .nil) (.node (444,[x0::T657,q20::T661,v1::T719,b0::c0::d0::q19::T85,b0::c0::d0::g0::y0::T41,[b0,c0,d0,g0,f0,o0,m30],b0::d0::e0::w2::T189,v0::T736,[b0,d0,e0,g0,n24,f0]]) .nil .nil))))
def R6_93 : CT := .node (429,[j0::T771]) S6_26 S6_27
def R6_94 : CT := .node (413,[j0::z0::T495,l2::T784,b0::c0::e27::T245,b0::c0::d0::k3::T203]) R6_92 R6_93
def S6_28 : CT := (.node (453,[j0::c0::d1::T292,h1::T690,u18::T661,b0::e22::T436,b0::i4::T572,b0::c0::d0::e0::j1::T6,b0::c0::d0::e0::n7::T0,b0::k2::T528,y1::T729]) (.node (449,[h0::T801,c0::k2::d0::e0::T194]) (.node (447,[j0::d0::f1::T353,z1::T717,b0::c0::d0::e0::b7::T20,b0::c0::d0::e0::h6::T5,b0::T765,b0::i10::T572,c0::d0::T617]) (.node (446,[v1::T729,b0::c0::d0::T377,b0::f3::T581,c0::d0::h5::T163]) .nil .nil) (.node (448,[x0::y1::T572,c0::d0::e0::g0::q0::T57]) .nil .nil)) (.node (451,[x0::T725,[b0,c0,d0,e0,g0,r34,f0],[c0,d0,e0,g0,f0,u2,a5],d0::e0::m0::g0::T235]) (.node (450,[m14::T767,h0::T708,j0::c0::T506,j0::T749,p0::b0::c0::d0::e0::T16,z1::T661,h2::T718,h2::T782,u18::T717,b0::i4::T433,b0::i4::T487,b0::c0::h22::T245,b0::c0::i10::T245,[b0,c0,d0,e0,g0,f0,x31],b0::d0::e0::n7::T189,j0::T457]) .nil .nil) (.node (452,[h0::T767,x0::T724,b0::T740,b0::x6::d0::f24::T85,b0::d0::e0::u3::T200]) .nil .nil))) (.node (457,[x0::y1::T430,n2::T717,b0::r0::e0::u0::T151,b0::c0::d0::h29::T208,b0::c0::d0::e0::y27::T0,b0::c0::d0::e0::p28::T0,c0::c2::T560,c0::d0::e0::g0::q0::T65]) (.node (455,[h0::T798,[j0,c0,d0,e0,g0,f0,j31],[j0,d0,e0,g0,f0,w0,w1],w19::h1::T436,b0::i22::T436,c0::d0::m0::g0::t6::T59]) (.node (454,[x0::T700,b0::c0::d0::e0::a1::T8,[b0,c0,d0,e0,g0,u17,f0],b0::c0::f1::T341,[b0,c0,e0,g0,f0,f27,i1],b0::d0::h29::T425,b0::d0::e0::u3::T195,s2::T729,c0::d0::e0::h5::T157,c0::d0::e0::m0::T201,c0::d0::e0::q0::e1::T57]) .nil .nil) (.node (456,[r2::T697,j0::T741,v1::d0::T609,b0::t0::T492,b0::z0::T465,b0::T734,b0::j22::T549]) .nil .nil)) (.node (459,[x0::T686,v1::T748,c0::d0::T615,c0::d0::e0::g0::i7::T35,[d0,e0,g0,q0,f0,w0,y2]]) (.node (458,[h0::T756,j0::c0::T574,v0::T792,c0::k2::T577]) .nil .nil) (.node (460,[a25::T654,p0::T690,n2::T661,m5::T801,T676]) .nil .nil))))
def S6_29 : CT := (.node (469,[j0::T668,j0::T704,j0::q4::T572,h1::s2::T458,d2::T743,m5::T756,b0::w23::T445,b0::c0::d1::T280,b0::c0::d0::e0::a1::T4,b0::c0::k0::T330,v18::T744]) (.node (465,[v2::T717,b0::b22::T533,b0::T623,c0::d0::e0::T205]) (.node (463,[n1::d0::T606,l2::c0::d0::e0::r6::T0,m5::T767,b0::f15::T436,[b0,c0,d0,e0,g0,u34,f0],b0::t23::T531,c0::d0::e0::m0::T209,q1::T572]) (.node (462,[b0::c0::d0::e0::g1::T83,b0::i0::T553,c0::d0::e0::g0::q0::T58]) .nil .nil) (.node (464,[c12::T661,[b0,c0,d0,e0,g0,f0,d15],z0::c2::T572]) .nil .nil)) (.node (467,[j0::c0::d0::e0::g0::T29,z35::T684,e14::T659,b0::c0::d0::q15::T85,b0::d0::e0::g0::y6::T46,s2::T748,z0::T741]) (.node (466,[j0::c0::T522,j0::c0::d0::a33::T85,n1::T768,l2::T755,l2::T763,x0::y1::T448,b0::c0::b1::T305,y1::T748,c0::d0::e0::o2::T201,b0::c0::r4::T137,T739]) .nil .nil) (.node (468,[j0::p0::T508,j0::c3::T436,v2::T661,z6::T750,g3::T745,g3::c0::T551,b0::c0::d0::e0::u28::T0,b0::d0::e0::c4::T181,c0::d0::e0::m0::T202,T685,T696]) .nil .nil))) (.node (473,[j0::d0::T635,b0::c0::d9::T245,b0::d0::e0::l5::T189,c0::l34::T540]) (.node (471,[b0::c0::f1::e0::u4::T7,b0::c0::u5::T332]) (.node (470,[h0::T754,j2::T766,j0::h1::T476,j0::x0::T559,j0::c0::d1::T344,j0::c0::d0::e0::j1::T13,j0::c0::T607,l2::c0::z21::T245,d2::T762,m5::b0::T476,t2::T767,b0::c0::d0::e0::w28::T0,[b0,c0,d0,e0,g0,y6,f0],c0::d0::e0::e31::T131,i25::T436]) .nil .nil) (.node (472,[j0::c0::T520,c0::u14::T546,c0::d0::e0::m33::T163,c0::d0::e0::k20::T0]) .nil .nil)) (.node (475,[b2::T649,f2::j0::c0::T254,l1::j0::T503,n9::T779,j2::j0::c0::T265,j0::c0::d1::T261,n1::h1::T436,y18::T771,b0::o31::T436,x0::T465]) (.node (474,[b0::t4::T534,b0::y16::T572,b0::c0::d0::k0::T129,[b0,c0,e0,j1,g0,c5,k1],b0::c0::e0::l7::T171,b0::d0::f1::e0::g0::T78]) .nil .nil) (.node (476,[j0::T770,z6::b0::T458,s12::T661,t2::T756,b0::c0::d0::e0::T129,c0::i3::T514,d0::e0::j1::c4::T164]) .nil .nil))))
def R6_95 : CT := .node (461,[r1::T656,b0::t0::T467,b0::c0::d0::e0::f6::T10]) S6_28 S6_29
def S6_30 : CT := (.node (485,[h0::T659,b0::r22::T485,b0::d0::e0::l7::T213,k19::T436]) (.node (481,[h2::T783,b0::c0::d0::q28::T85,q18::T436]) (.node (479,[j0::T701,b0::c0::d0::e0::j1::T2,b0::c0::d0::e0::l7::T11,b0::k4::T572,b0::d0::T606,b0::d0::e0::g0::T224,c0::d0::j27::T324,c0::d0::e0::f0::k1::T84]) (.node (478,[b0::r0::T463,v18::T728,c0::k25::T584]) .nil .nil) (.node (480,[j0::z0::T433,j0::z0::T487,b0::c0::d0::b26::T85,b0::c0::d0::f13::T85,b0::c0::r4::T332,[b0,c0,e0,r6,g0,e1,c1],b0::c0::e0::g0::c5::T31,q11::T756]) .nil .nil)) (.node (483,[s7::T661,j0::z0::T572,j0::c0::d0::e0::T120,b0::r3::T493,b0::a23::T436,b0::c0::d0::f1::T137,[b0,c0,d0,e0,g0,t31,u2],c0::y4::T340]) (.node (482,[h0::i0::T559,j0::c0::T523,n1::p0::T436,z1::T773,a21::T671,[b0,v0,d0,e0,g0,y0,w0],b0::r0::T606,b0::t0::d0::u0::T169,b0::j13::T436,b0::s5::c0::d0::T204,b0::c0::b1::T254,b0::c0::k4::T245,b0::c0::s4::T345,[b0,c0,d0,e0,n6,g0,e4],b0::T768,b0::c0::e0::a1::T217,d0::e0::m0::j1::T161,k19::T572]) .nil .nil) (.node (484,[j0::c0::T591]) .nil .nil))) (.node (489,[e8::T661,n0::T767,s18::T522,c0::y4::T324,T796]) (.node (487,[n0::T708,c0::m4::T555,[c0,d0,e0,m0,g0,f0,p10],c0::d0::m0::a1::T187]) (.node (486,[j0::T733,n0::T801,b0::q21::T436,b0::r3::T546,b0::c0::T501,s11::T756,c0::d1::T584,c0::d0::s0::T364,[c0,d0,e0,m0,g0,q2,k1],c0::d0::e0::T424]) .nil .nil) (.node (488,[j0::c0::d0::e0::g0::T15,h1::T717,h1::s2::T506,[b0,d0,e0,g0,s6,w0],c0::d0::e0::w6::T27]) .nil .nil)) (.node (491,[a0::T671,l1::j0::T518,x3::T706,r2::T724,x4::T695,h1::T661,T671]) (.node (490,[h2::T787,b0::z0::T494,[b0,c0,e0,n7,g0,r27,f0],b0::c0::y4::T203,b0::c0::v5::T171,c0::c2::T294,c0::d0::k0::T123]) .nil .nil) (.node (492,[x0::y1::T486,n0::T798,b0::w25::T436,[c0,d0,e0,g0,q0,o0,k1],i4::T493,T752]) .nil .nil))))
def S6_31 : CT := (.node (501,[j0::o4::T436,x0::p9::T436,b0::f23::T436,b0::c0::d0::m0::T183,l2::T572]) (.node (497,[j0::z35::T436,b0::v0::T454,b0::c0::d0::e0::a1::T56,b0::c0::d0::e0::c4::T13,[b0,c0,d0,e0,g0,g7,w0],[b0,c0,d0,e0,g0,y0,m6],b0::T794,b0::b1::T553,b0::d0::e0::u0::T169,c0::d0::q5::e0::g20::T0,c0::d0::e0::r14::T164]) (.node (495,[j0::c0::T505,p0::T717,n0::T756,[b0,c0,d0,e0,g0,f0,h18],b0::c0::d0::g0::q0::T41,b0::b1::T521,b0::d0::o1::T343,r0::T785,b0::c0::d0::v5::T11,b0::c0::h27::T85]) (.node (494,[j0::c0::d0::g0::T230,b0::a13::T436,c0::d0::f1::m0::T142,d0::q5::e0::g20::T189,d0::e0::r14::T412,T707]) .nil .nil) (.node (496,[f7::T767]) .nil .nil)) (.node (499,[n1::T777,c0::d0::m0::a1::T181]) (.node (498,[r2::T686,x1::T708,j2::T697,v2::T669,p0::T661,b0::b5::T521,b0::c0::d0::e0::d29::T0,s5::T767,[c0,d0,f1,e0,g0,f0,y14],[c0,d0,e0,m0,g0,o0,k1],c0::d0::m0::a1::T155,[c0,d0,e0,f0,m7,y14]]) .nil .nil) (.node (500,[x1::T767,s19::T749,b0::b5::T553,b0::a24::T450,b0::c0::d0::T379,b0::d0::q3::T318,s2::c0::T527]) .nil .nil))) (.node (505,[h0::b0::T516,l0::b0::c0::d0::T120,r1::T661,b0::s5::T476,b0::z3::T559,b0::c0::d0::e0::T167,j0::T592]) (.node (503,[x0::b0::d0::r5::T169,f7::b0::T476,d28::T661,b0::c0::d0::y5::T100,b0::d1::d0::q3::T149,[b0,d0,e0,g0,f0,w3,e4],[c0,d0,e0,w2,g0,v10,f0],[c0,d0,e0,g0,f0,u2,h12]]) (.node (502,[j0::c0::T613,f7::T756,r1::T717,b0::c0::d0::e0::s26::T0,b0::d0::e0::g0::e7::T46,s5::c0::i20::T245,c0::d0::e0::m0::u11::T0,c0::d0::m0::T145]) .nil .nil) (.node (504,[p14::T661,b0::k24::T436,b0::c0::d0::j25::T85,b0::c0::d0::e0::g0::T14,b0::d0::e0::f6::T189,s5::T756,c0::d0::e0::m0::T141,c0::d0::e0::u0::T206,j0::T485,T653]) .nil .nil)) (.node (507,[n0::v1::T517,n0::T754,b0::j23::T467,b0::g4::T493,b0::c0::o27::T245,b0::c0::d0::f1::T128,b0::T753]) (.node (506,[x1::T756,h1::T672,b0::t0::T455,b0::c0::m4::T293,b0::c0::d0::q3::T149,b0::c0::d0::e0::l5::T4,[b0,c0,d0,e0,g0,f0,e30],c0::k25::T245]) .nil .nil) .nil)))
def R6_96 : CT := .node (493,[j14::T745,a25::T725,b0::c0::d0::e0::b18::T0,t4::T750,c0::i0::T599,c0::d0::f1::T392,c0::d0::e0::g0::w6::T38]) S6_30 S6_31
def R6_97 : CT := .node (477,[b0::y16::T436,b0::c0::d0::n7::T230,[b0,c0,d0,g0,f0,x5,g1],t0::T465]) R6_95 R6_96
def R6_98 : CT := .node (445,[j0::T684,d2::T789,b0::a23::T585,d0::e0::g0::q0::T235,c0::d0::T399]) R6_94 R6_97
def R6_99 : CT := .node (381,[c19::T777,b0::p7::T436,b0::c0::d0::e0::h7::T27,b0::c0::d0::e0::n6::T10,b0::c0::T553,b0::m3::T570,c0::d1::k2::T292,c0::d0::e0::m0::T155]) R6_91 R6_98
def R6_100 : CT := .node (254,[p0::T664,g3::T717,b0::T800,s2::T783,c0::e0::m0::e2::T171]) R6_84 R6_99
def S6_32 : CT := (.node (516,[h0::T655,c21::T661,x0::T745,l0::T785,u19::T761,b0::c0::d0::e0::T119,[b0,c0,d0,e0,g0,f0,b13],b0::d0::e0::g0::a7::T46]) (.node (512,[j0::c0::j6::T245,d2::T783,b0::c0::a16::T245,[b0,c0,d0,e0,g0,y0,g6],b0::d0::e0::T418,z3::T785,[b0,c0,e0,g0,c5,k1],[b0,c0,e0,g0,e1,q6]]) (.node (510,[f2::T766,l1::T752,n2::T699]) (.node (509,[j0::T674,[b0,c0,d0,e0,g0,y0,u32],b0::c0::d0::r5::T171,b0::c0::y4::T362,c0::d3::T556]) .nil .nil) (.node (511,[j0::d0::q5::T353,s14::T745,b0::c0::d0::e0::e7::T31,c3::T793,c0::c2::T577,[b0,c0,d0,e0,g0,t31],d0::e0::v11::T189]) .nil .nil)) (.node (514,[j0::c0::d0::q5::T85,b0::a22::T556,b0::c0::d0::n27::T85,b0::d0::e0::u3::y8::T0,b0::q4::T370,b0::m3::T262,b0::d0::T311,b0::T588,c0::d0::e0::v11::T0,d0::e0::c4::T164]) (.node (513,[h0::T695,p0::T672]) .nil .nil) (.node (515,[h1::b0::c0::d0::T230,l2::c0::T636,p2::T778,b0::v3::T576,b0::c0::v4::T359,b0::c0::d0::e0::j1::T70,[b0,c0,d0,e0,n7,f0,z5],b0::T777,c0::d3::T540,[c0,d0,e0,m0,g0,f0,p33],[c0,d0,e0,g0,q0,f0,a6]]) .nil .nil))) (.node (520,[x0::c3::T540,b0::c0::d0::f1::T187,b0::y3::T583,b0::d1::T603,b0::d7::T559,b0::d0::e0::r5::T169,b0::d0::e0::u0::T167,d0::e0::m0::T161]) (.node (518,[j0::T793,n2::T677,b0::c0::d0::f1::T106,b0::c0::d0::h29::T201,b0::c0::d0::h5::T205,[b0,d0,e0,g0,w0,w3,k1],e3::T767,t0::T745,b0::T637]) (.node (517,[n1::T767,[d2,c0,d0,e0,g0,f0,l31],[c0,d0,e0,g0,q0,f0,o6],j0::b0::T370,T664]) .nil .nil) (.node (519,[i24::T661,x2::T767,b0::T726,b0::z0::T471,b0::c0::k25::T340,b0::c0::d0::e0::h6::T13,b0::c0::d0::e0::g0::T19,b0::y3::c9::T245,c0::d0::e0::v5::T164,c0::d0::m0::g0::e1::T59,c20::T436]) .nil .nil)) (.node (522,[j0::n0::T490,y18::T770,n0::T659,b0::c0::d0::e0::o13::T0,[b0,d0,e0,g0,f0,w0,i2],d1::k2::T572]) (.node (521,[x3::T665,x3::T692,j0::c0::d0::e0::T194,h1::T669,[b0,c0,d0,e0,g0,w3,k1],b0::d1::T542,b0::d0::s0::T326,b0::d0::q5::T396,b0::d0::e0::u3::T189,c0::d0::e0::m0::T178]) .nil .nil) (.node (523,[j0::r3::T560,n1::T756,b0::r0::i0::T332,b0::c0::T603,b0::c0::r4::T343,b0::c0::s0::T342,b0::f1::T623,[c0,d0,e0,m0,g0,f0,o6],c0::d0::e0::a1::T163]) .nil .nil))))
def S6_33 : CT := (.node (532,[[j0,c0,d0,e0,g0,f0,z5],h1::T698,b0::b32::T436,b0::d0::e0::u0::T2]) (.node (528,[j0::b0::c0::s4::T85,j0::c0::d0::e0::T200,p0::T669,b0::c0::d0::q3::T101,c0::b1::T599]) (.node (526,[b0::c0::z4::T406,b0::c0::d0::e0::c33::T0,b0::c0::d0::v5::T203,b0::c0::n27::T327,b0::d0::T603,b0::d0::r4::T343,b0::d0::s0::T342,b0::d0::e0::g0::c7::T46,c0::m20::T560,f21::T436]) (.node (525,[j0::T713,[p0,b0,d0,e0,g0,g6,w0],x0::T710,x2::T756,b0::c0::k25::T324,b0::c0::d0::r17::T85,b0::c0::d0::e0::T196,[b0,c0,d0,e0,g0,c6,k1],b0::c0::d0::e0::a7::T31,b0::d1::d0::q3::T101,c0::d1::T526,c0::k2::T530,c0::k2::T572,c0::d0::e0::m0::T149]) .nil .nil) (.node (527,[j0::d0::T638,p2::T776,b0::n3::T440,b0::t0::T517,[b0,c0,d0,f1,e0,r6,g0],b0::c0::d0::k5::T184,[b0,c0,d0,e0,g0,x32,i1],[b0,c0,d0,e0,g0,f0,e6],b0::d0::f1::e0::j1::T10,b0::d0::e0::T176]) .nil .nil)) (.node (530,[h0::T694,j0::T780,b0::r0::T542,b0::c0::l32::T245,[b0,c0,d0,e0,g0,g1,m6],b0::c0::d0::e0::q0::T29,b0::T801]) (.node (529,[j0::c0::d0::h5::T163,b0::r3::T559,b0::c0::s4::T344,b0::c0::T558,b0::c0::T643,z0::T793,c0::d0::m0::a1::T156]) .nil .nil) (.node (531,[[j0,c0,d0,e0,g0,f0,c10],p0::b0::f3::T267,z1::T711,c0::d1::k2::T272,c0::m4::T531,d0::e0::m0::s1::T169]) .nil .nil))) (.node (536,[v34::T661,b0::t4::T522,b0::z0::T528,b0::c0::f19::T245,b0::m3::T583,b0::T798,[b0,d0,e0,g0,f0,w0,a9],s2::c0::d0::r10::T85]) (.node (534,[b0::t0::c0::d0::y5::T0,b0::c0::b19::T245,b0::c0::e0::l7::T226,b0::c0::e0::g0::c5::T51,r0::T746,c0::k0::T632]) (.node (533,[h0::i0::T556,j0::r0::T495,j0::c0::k0::T340,g3::b0::T563,l0::c0::d0::m0::T164,m5::b0::c0::d0::T206,[n0,c0,d0,e0,g0,q0,o0],b0::c0::m4::T349,[b0,c0,d0,e0,h6,g0,y2],b0::T767,b0::d0::e0::q23::T201,b0::c0::d0::i30::T0]) .nil .nil) (.node (535,[l1::T664,v0::T785,i4::c0::o22::T245]) .nil .nil)) (.node (538,[h1::T660,b0::v28::T436,b0::c0::d0::e0::g0::T18,c0::T536]) (.node (537,[x35::T661,b0::c0::i20::T245,b0::c0::d0::e0::n12::T0]) .nil .nil) (.node (539,[p0::T698,z6::b0::c0::d0::e0::T62,b0::c3::T545,b0::i4::c0::T334,[b0,c0,d0,e0,f6,g0,q2],b0::T756,[b0,c0,d0,e0,g0,f0,a9],b0::d0::l6::e0::u0::T10,b0::d0::e0::u3::T138,l3::T767,c0::d0::e0::w2::T183]) .nil .nil))))
def R6_101 : CT := .node (524,[j0::h1::T483,j0::c0::d1::T358,j0::c0::s0::T358,j0::c0::T638,d2::b0::T495,b0::c0::d0::l6::T100,b0::c0::d0::q5::T138,b0::c0::T542,[b0,d0,e0,g0,f0,e6,w0],e3::T756,c0::q1::T533]) S6_32 S6_33
def S6_34 : CT := (.node (548,[j0::c0::d0::e0::T205,[b0,c0,d0,e0,g0,q0,m6],[b0,c0,d0,e0,g0,q6,i1],b0::d0::e0::o2::T189,[b0,d0,e0,g0,f0,w0,z13]]) (.node (544,[h0::T716,p0::T679,v1::c0::d0::e0::a28::T0,v1::c0::T576,b0::v0::T459,b0::d0::e0::u0::T168]) (.node (542,[j0::c0::e0::u0::T195,b0::d0::f1::e0::h7::T10,c3::T739]) (.node (541,[l2::T771,v1::T797,v1::d0::e0::T420,j0::T492]) .nil .nil) (.node (543,[j0::c0::T500,b0::d4::T559,b0::c0::d0::e0::n6::T13,[b0,c0,d0,e0,g0,g7,f0],o5::T767,c0::k2::T543]) .nil .nil)) (.node (546,[[b0,c0,d0,e0,g0,s6,e17],b0::d0::y5::T353,c0::d0::f1::m0::T157,[c0,d0,e0,g0,q0,k14,f0],j0::T467,c0::d0::m0::T175]) (.node (545,[b4::T765,p0::T660,b0::r3::d0::e0::d29::T0,[b0,c0,d0,e0,g0,g6,g1],l3::T756,[b0,c0,e0,g0,f0,f27]]) .nil .nil) (.node (547,[b0::z2::T559]) .nil .nil))) (.node (552,[b0::c0::e0::g0::r27::T42,b0::d0::e0::a1::T215]) (.node (550,[n0::T695,b0::j7::d0::l24::T85,c0::q1::T560,c0::d0::f1::T322]) (.node (549,[j0::T739,h1::T677,b0::c0::y3::T257,b0::c0::d0::f1::T97,b0::c0::d0::y5::T85,o5::T756]) .nil .nil) (.node (551,[a20::T661,l0::T715,v1::T710,b0::c0::d0::k5::T131,b0::c0::d0::e0::f6::T5,b0::T754,b0::c0::T573,b0::c0::l4::T332,[c0,d0,f1,e0,h6,g0,q0],l2::T432]) .nil .nil)) (.node (554,[j0::l0::T495,b0::c0::d0::e0::m0::T8,b0::c0::d0::n5::T131,[b0,d0,e0,g0,w0,c1,i1],c0::d0::e0::p6::T164]) (.node (553,[[j0,c0,d0,e0,g0,r9,f0],d2::T656]) .nil .nil) (.node (555,[l11::T661,l0::T746,c0::b6::T556]) .nil .nil))))
def S6_35 : CT := (.node (564,[c0::d0::e0::m0::T197,[c0,d0,e0,g0,f0,q2,u2]]) (.node (560,[j0::t0::T465,x0::T765,z0::T739,i22::d0::e0::g0::q0::T62,c0::d0::e0::m0::T143,d0::e0::h7::h21::T189]) (.node (558,[j0::x0::T465,w19::T695,c0::d0::e0::g0::q0::T53]) (.node (557,[[l2,c0,d0,e0,g0,f0,p31]]) .nil .nil) (.node (559,[b0::r0::e0::a1::T156,b0::w24::T436,b0::d0::e0::u3::m15::T0]) .nil .nil)) (.node (562,[j0::T786,j0::c0::u5::T358,[h1,c0,d0,e0,g0,q0,s6],l2::T749,b0::r3::T570,t0::T765,d0::e0::g0::q0::a2::T46]) (.node (561,[b0::c22::T436,c0::b6::T540,c0::d0::h5::T139]) .nil .nil) (.node (563,[b2::T767,h2::T717,b0::c0::d0::e0::w2::T13,[b0,c0,d0,e0,g0,a7,o0],[b0,c0,d0,e0,g0,q0,g6],b0::c0::d0::r5::T195,b0::i0::T559,c0::d0::e0::h7::h21::T0]) .nil .nil))) (.node (568,[h1::c0::d0::e0::m0::T6,b0::c0::e0::u4::n10::T0,b0::T439]) (.node (566,[j0::b0::T490,n0::b0::c0::T254,h2::T661,b0::T732,i22::d0::e0::m0::T206,c0::u14::T556,c0::d0::a33::T322,c0::d0::e0::g0::w6::T27,b0::l22::T245]) (.node (565,[a0::T714,b0::c0::d0::e0::w6::T57,[b0,c0,d0,g0,f0,w4,i1],[b0,c0,e0,g0,t6,f0,f27],[c0,d0,e0,f6,m0,j1,g0],c0::d0::e0::g0::q0::T34,T714,T428]) .nil .nil) (.node (567,[b0::T738,b0::c0::d1::T282,b0::c0::z4::T292,b0::c0::d0::T312,b0::c0::T597,b0::c0::j4::T344,b0::d0::f1::u3::T184,b0::d0::l6::T353,[c0,d0,e0,g0,q0,f0,e9]]) .nil .nil)) (.node (570,[b0::v0::T542,b0::c0::d0::f1::p5::T0,b0::c0::d0::l6::T85,h19::T727,c0::i0::T584]) (.node (569,[b2::T756,[h1,b0,c0,d0,g0,s6,i1],h1::T723,x0::T734,b0::c0::d0::e0::m0::T4,b0::c0::d0::e0::n7::T13,b0::c0::d0::g0::c5::T41]) .nil .nil) (.node (571,[j0::c0::d0::e0::w6::T27,b0::d0::q3::e0::T194,t0::T734,c0::d0::e0::m0::T173,c0::d0::m0::a1::T201,y1::T471]) .nil .nil))))
def R6_102 : CT := .node (556,[h0::T667,p0::T677,b0::t3::t0::T260,b0::c0::d0::e0::g14::T0,b0::c0::r4::T352,[c0,d0,f1,e0,f0,m7,y14],c0::d0::f1::m0::T206,j2::T465]) S6_34 S6_35
def R6_103 : CT := .node (540,[j2::T686,b0::c0::d0::e0::y0::T56,b0::d3::T531,b0::d0::e0::c4::T201,b0::d0::e0::g0::g7::T46,b0::d0::e0::g0::y0::T45,c0::k0::T620]) R6_101 R6_102
def S6_36 : CT := (.node (580,[t1::T648,v2::T697,b0::r3::T556,b0::c0::r4::T324,b0::d0::q3::T358,c0::d0::e0::g20::T189]) (.node (576,[j34::T661,b0::r0::T465,b0::r3::T558,c0::d0::e0::T377,[c0,d0,e0,g0,f0,o0,u2],[c0,d0,e0,g0,f0,m7,y14]]) (.node (574,[j0::T671,b0::c0::T604,v0::T746]) (.node (573,[j0::v0::T495,j0::c0::d0::k0::T123,b0::i4::T474,b0::c0::d1::T247,[b0,c0,d0,e0,f0,s6,i1],[b0,c0,d0,e0,f0,x5,k1],[b0,c0,d0,e0,f0,g1,m7],b0::y3::T549,[c0,d0,e0,m0,g0,f0,e9],[c0,d0,m0,g0,f0,c1,i1]]) .nil .nil) (.node (575,[r2::T702,h0::T792,j0::T752,h1::T766,v1::d0::T627,b0::c0::d0::f1::T89,[b0,c0,d0,e0,g0,e1,s6],c0::d0::k0::T337,c0::d0::e0::e2::T206,[c0,d0,m0,g0,f0,i1,z5]]) .nil .nil)) (.node (578,[x1::T694,v1::T761,[b0,c0,d0,e0,g0,f0,j33],b0::d0::x24::T353,c0::c2::T524,c0::c2::T530,c0::c2::T572]) (.node (577,[w5::T767]) .nil .nil) (.node (579,[l0::T666,b0::t4::c0::T271,b0::c0::d0::v5::T157,c0::d0::h5::T179]) .nil .nil))) (.node (584,[a0::T750,b0::w5::T476,b0::c0::z4::T344,b0::c0::d0::e0::T170,t3::T767,z0::c0::c2::T294,i4::T748,T750,T470]) (.node (582,[j0::t34::T436,j0::b1::T522,p0::T766,l2::c0::d1::T344,l2::c0::T607,b0::r0::T438,b0::c0::d0::e0::T136,b0::d0::e0::g0::n24::T51]) (.node (581,[n0::T716,b0::c0::d0::x24::T85,[b0,c0,d0,e0,g0,g6,z13],b0::d0::e0::g0::i7::T46,d0::f1::T390]) .nil .nil) (.node (583,[j0::b0::c0::z4::T85,b0::c0::T645,w5::T756,d0::e0::h21::T189]) .nil .nil)) (.node (586,[b0::r3::T540,s2::T761,z0::T752,j0::T462,c0::d0::e0::h21::T0]) (.node (585,[o7::T661,l2::d0::T635,b0::z0::T447,b0::c0::d0::h5::T138,b0::d0::e0::j35::T189,y1::T761]) .nil .nil) (.node (587,[j0::p0::c0::T265,j0::T653,r0::T741]) .nil .nil))))
def S6_37 : CT := (.node (596,[j0::r28::T436,c0::c2::T543,c0::v4::T540,f2::T465]) (.node (592,[j0::c0::z2::T358,u19::T777,b0::y3::d0::e0::T182]) (.node (590,[h0::T760,j0::c0::d0::e0::T239,t3::T756,c0::v4::T556]) (.node (589,[j0::u31::T436,b0::m3::T549,[b0,d0,e0,g0,f0,s6,e17],c0::T547]) .nil .nil) (.node (591,[j0::h3::T436,h2::T781,b0::c0::d1::T253,b0::c0::d0::e0::q0::T56,b0::x21::T524,b0::d0::f1::T384,s19::T492]) .nil .nil)) (.node (594,[j0::c0::d5::T245,j0::d1::T572,j0::d0::T608,d2::T717,b0::c0::T502,b0::c0::d0::e0::n21::T0,b0::c0::l4::T343,b0::q4::T588,i22::T540]) (.node (593,[u20::T661,b0::c0::r12::T245,b0::c0::d0::l5::T151]) .nil .nil) (.node (595,[g3::T801,m12::T661,[b0,c0,d0,e0,g0,f0,r31],b0::d0::e0::g0::y0::T77]) .nil .nil))) (.node (600,[l1::T735,j0::x0::T456,j0::T664,j0::v0::T449,j0::r0::T433,j0::r0::T487,j0::t0::T472,b0::t25::T436,b0::c0::g23::T245,b0::c0::d0::e0::i17::T0,b0::c0::d0::u0::T239,c0::k2::T547,d0::e0::f6::T132]) (.node (598,[u7::T659,l2::T733,g3::T767,b0::c0::c31::T245,b0::c0::h4::T344,b0::d0::e0::l7::T189,b0::i0::T249]) (.node (597,[y9::T661,j0::b0::T489,j0::T744,j0::T747,j0::T779,z35::T752,l0::T684,d2::T661,b0::l8::T436,b0::c0::q4::T249,b0::c0::d0::e0::T133]) .nil .nil) (.node (599,[p1::T717,j0::c0::f1::T330,b0::c0::s35::T245,b0::d0::e0::k3::T169,c0::u1::T556,c0::d0::e0::g0::w6::T42]) .nil .nil)) (.node (602,[p1::T661,h1::x9::T436,b0::e35::T522,[b0,c0,d0,e0,g0,f0,j11],b0::t22::T519,t3::T754]) (.node (601,[b0::c0::d1::T341,b0::c0::d0::e0::j1::T11,b0::c0::d0::e0::l7::T0,[b0,c0,d0,e0,g0,e1,i6],b0::c0::s0::T341,b0::c0::e0::g0::c5::T46]) .nil .nil) (.node (603,[h0::p2::T436,j0::r0::T530,j0::r0::T572,j0::z0::T474,j0::c0::b1::T262,j0::c0::d1::T272,h1::T697,z6::b0::h24::T245,c20::T770,[b0,c0,d0,k0,e0,g0,n33],b0::c0::d0::e0::r36::T0,[b0,c0,e0,g0,c5,u15,f0],b0::m3::d0::e0::T145]) .nil .nil))))
def R6_104 : CT := .node (588,[l2::T770,b0::c0::d0::e0::j35::T0,b0::c0::l4::e0::T129,b0::c0::e0::p6::a1::T12,b0::c0::e0::u4::T151,b0::d0::e0::r6::b24::T0,i22::T556]) S6_36 S6_37
def S6_38 : CT := (.node (612,[j0::d0::e0::T396,n0::T792,b0::p25::T436,[b0,c0,d0,e0,g0,f0,l33],j0::T517]) (.node (608,[j0::c0::i0::T358,l0::T741,u20::T672,b0::c23::T436,b0::z0::T489,b0::c0::i5::T245,[b0,c0,d0,e0,g0,p35,f0],b0::T575]) (.node (606,[j0::T728,b0::c0::p21::T245,b0::c0::c25::T343,[c0,d0,e0,g0,q0,f0,a30]]) (.node (605,[p3::T767,b0::c0::d0::T297,b0::i5::T572,b0::i0::T542,c0::u1::T540,c0::b1::T584,[c0,d0,m0,g0,f0,i1,a5]]) .nil .nil) (.node (607,[p0::b0::l4::T353,b0::c0::d0::v29::T85,b0::c0::d0::y5::T113,b0::c0::d0::e0::r6::T12,b0::c0::d0::e0::l7::T31,b0::c0::d0::T341,b0::d0::b28::T353,b0::d0::e0::j1::T213]) .nil .nil)) (.node (610,[p0::T697,d34::T756,b0::r0::T494,b0::c0::d0::b28::T85,b0::i0::T558,b0::q4::T550,b0::d0::e0::g0::y0::T55,c0::d0::e0::k20::T195]) (.node (609,[n2::T700,b0::c0::d0::e0::o2::T56,c0::i0::T526,T789]) .nil .nil) (.node (611,[a0::T706,p3::T756,p0::T719,b0::z0::T440,b0::d0::e0::u3::T181,o14::T767,T706]) .nil .nil))) (.node (616,[l1::T742,g3::b0::t0::T245,b0::v0::T465,b0::c0::d0::e0::i28::T0,l2::T485]) (.node (614,[[j0,c0,e0,g0,f0,o0,c1],c0::m4::T551,b0::d0::v5::T189]) (.node (613,[j0::c0::T532,j16::T661,g19::T661,[b0,d0,e0,u3,g0,f0,v17],c0::d0::e0::o20::T201,c0::e0::j1::w2::T166]) .nil .nil) (.node (615,[j0::T758,b0::c0::T515,c0::k2::T569]) .nil .nil)) (.node (618,[d2::c0::d0::e0::T143,v1::d0::e0::g0::T224,c0::o22::T540,[b0,c0,d0,e0,g0,x32]]) (.node (617,[c0::m4::T632,c0::d0::e0::g0::w6::T20,T689]) .nil .nil) (.node (619,[[b0,c0,d0,e0,g0,f0,e32],b0::c0::e0::u0::T166]) .nil .nil))))
def S6_39 : CT := (.node (629,[b0::c0::s17::T245,[b0,c0,d0,e0,g0,s6,c1],s2::T768,b0::d0::e0::b24::T0]) (.node (625,[b0::c24::T447,c0::d0::e0::g0::q0::T41]) (.node (623,[j14::T767,j0::z3::T436,h1::b0::c0::y4::T97,y19::T761,c0::d0::e0::m0::T163,s18::T436,b0::d0::f1::T115]) (.node (622,[l1::r0::T518,v2::T686,d2::T781,b0::a24::T436,b0::c0::g26::T343,[b0,c0,d0,e0,g0,z26,f0],b0::d0::e0::h7::T213,c0::d0::e0::g0::m2::T62,[c0,d0,e0,g0,x14,f0]]) .nil .nil) (.node (624,[j0::l0::T572,[b0,d0,e0,g0,f0,g6,z13],u24::T756,c0::d0::e0::b12::T131,c19::T572]) .nil .nil)) (.node (627,[j0::l0::T436,h1::T658,[b0,c0,j7,d0,e0,g0,v33],b0::c0::l4::T352,v0::T741,z0::c0::m4::T340,c19::T436,b0::q4::T310,T712]) (.node (626,[b0::c0::d0::b30::T85,[b0,c0,d0,e0,g0,f0,h13],[b0,c0,d0,e0,g0,t33],i4::T465]) .nil .nil) (.node (628,[b0::c0::k2::T292,b0::d0::e0::g0::g1::T77,y1::T768,c0::f3::T556,c0::i0::T554]) .nil .nil))) (.node (633,[x0::b0::c0::d0::r5::T27,n2::n0::T469,l28::T746,b0::z3::T472]) (.node (631,[b4::T767,l0::T701,b0::c0::k27::T245,b0::c0::d0::x29::T85,b0::c0::d0::e0::g0::T70,b0::c0::e0::u4::T169,[b0,d0,f1,e0,g0,w0,w1],c0::d0::e0::m0::T183]) (.node (630,[h1::T657,b0::c0::d1::T289,b0::c0::d0::s0::T137,b0::c0::d0::r5::T189,c0::d0::T613]) .nil .nil) (.node (632,[b0::c0::d0::e0::u33::T0,b0::c0::d0::g0::t6::T71,[b0,c0,d0,g0,f0,x5,i1]]) .nil .nil)) (.node (635,[y21::T661,j0::c0::d0::u5::T85,h1::s2::T572,l2::r3::T560,b0::c0::z2::T282]) (.node (634,[p0::T658,c0::f3::T540]) .nil .nil) .nil)))
def R6_105 : CT := .node (621,[j0::x0::T471,j0::r0::T543,v1::T768]) S6_38 S6_39
def R6_106 : CT := .node (604,[l1::j0::T462,x1::T667,h1::T719,g3::r0::T556,g3::T756,b0::c0::e0::a1::T209,b0::d0::e0::g0::c5::T46,c0::q1::T577]) R6_104 R6_105
def R6_107 : CT := .node (572,[j0::T796,h3::T741]) R6_103 R6_106
def S6_40 : CT := (.node (644,[j0::c0::T529,j0::c0::d0::h5::T139,p0::T725,x0::T708,v6::T661,[b0,d0,e0,g0,f0,w0,a4],c0::b1::T526]) (.node (640,[j0::b0::T479,h1::T700,p0::b0::c0::l4::T95,b0::c0::i12::T245,b0::b1::T542,c0::d1::T600,c0::d0::s0::T392,c0::d0::T647]) (.node (638,[x3::T717,j0::c0::d7::T245,j0::c0::d0::e0::T137,h1::T724,b0::w5::T483,s2::T447]) (.node (637,[b4::T756,h1::T725,p0::T657,b0::e12::T436,[b0,c0,d0,e0,g0,f0,n31],c0::x6::T526]) .nil .nil) (.node (639,[g22::T661,j2::T649,b0::r0::T471,T673]) .nil .nil)) (.node (642,[l2::T780,z6::T717,l0::T709,b0::T736,b0::d0::l24::T332,c0::d0::f1::T133]) (.node (641,[x3::T661,s14::T767,v6::T717,b0::c0::d0::b15::T85,[b0,c0,d0,e0,g0,m6,h13],[b0,c0,d0,e0,g0,i2,k1],b0::c0::p4::T344,b0::c0::r4::e0::i17::T0,T665,T692]) .nil .nil) (.node (643,[f2::T775,j0::v0::T572,j0::c0::b1::T358,j0::c0::d0::f1::T184,j0::c0::d0::e0::j1::T57,y18::T747,x0::T801,[b0,c0,d0,e0,g0,e6,k1],d0::e0::h6::x23::T164,b0::d0::e0::T214]) .nil .nil))) (.node (648,[f8::T661,j0::T714,f7::b0::c0::d0::u0::T59,b0::v0::T477,b0::c0::d0::r5::T138,t0::T767,a3::T767,c0::d0::e0::h5::T205,[c0,d0,e0,g0,f0,k1,u2],c0::d0::q5::T131]) (.node (646,[f2::T710,j0::T727,j0::c0::d0::T373,x0::T767,i11::T659,b0::t0::T508,b0::c0::m19::T245,b0::d0::e0::g0::q0::T77]) (.node (645,[h1::T686,p0::T724,z6::T661,b0::c0::k2::T344,b0::c0::d0::u5::T138,[b0,c0,d0,e0,g0,g11,f0],b0::c0::l4::T340,b0::c0::k0::T339,b0::q4::T534,t0::T801,c0::d0::f4::T340,T718,d0::q5::T390]) .nil .nil) (.node (647,[j0::r3::T436,p0::T700,b0::c0::d0::e0::w29::T0,b0::c0::d0::e0::T204,b0::c0::e0::j1::c5::T57,b0::c0::e0::r6::T195,b0::d1::T528,b0::d7::d0::s0::T110,b0::d0::q3::T310,b0::d0::q3::T353,b5::T746]) .nil .nil)) (.node (650,[v6::b0::T430,b0::v0::T494,[b0,c0,i0,d0,e0,g0,l33],b0::c0::h11::T245,b0::c0::d7::T270,b0::c0::k2::T261,b0::c0::s4::T310,b0::c0::T528,[b0,c0,d0,e0,g0,f0,o17],c0::d1::d0::T399,c0::m4::T546]) (.node (649,[p0::b0::d0::l5::T189,x0::T798,d28::T725,s19::c0::f1::T330,b0::c0::d0::e0::T144,[b0,d0,f1,e0,g0,e1,w0],r0::T793]) .nil .nil) (.node (651,[v1::d0::e0::T418,b0::c0::i0::T282,[b0,c0,d0,e0,g0,f0,z12],b0::c0::l4::T324,t0::T798,c0::d0::f4::T324,c0::e0::w2::T166]) .nil .nil))))
def S6_41 : CT := (.node (660,[l0::T688,b0::c0::a1::g0::e1::T59,c3::T750,c0::d0::n4::T340,[d0,e0,g0,q0,f0,w0,i9],b0::d0::e0::x23::T0]) (.node (656,[x3::T672,b0::r0::T528,b0::c29::T436,b0::z3::T471,b0::c0::d1::d0::e0::T26,b0::c0::s4::T245,b0::c0::k25::T363,[b0,c0,d0,e0,g0,f0,o16],b0::T792,T429]) (.node (654,[n1::T784,a35::T661,v1::T777,b0::s5::c0::d0::f1::T0,t0::T756,a3::T756]) (.node (653,[b0::d1::d0::q3::T112,b0::s4::T530,b0::s4::T572,[b0,d0,e0,g0,f0,w0,o16],b0::d0::T644,c0::e0::a1::T411]) .nil .nil) (.node (655,[[j0,c0,e0,g0,f0,c1,o3],b0::n3::T591,b0::c0::d0::s25::T85,b0::c0::d0::q25::T85,[b0,c0,d0,e0,g0,f0,v31],[b0,c0,d0,e0,g0,i6,c1]]) .nil .nil)) (.node (658,[j0::c0::d0::e0::T188,x0::r0::T540,b0::w21::T436,b0::s21::T436,b0::c0::e0::s26::T201,b0::d0::e0::p6::T153,[b0,d0,e0,g0,f0,d24,i1],c0::d0::e0::h6::T160,c0::d0::m0::T397,d0::k0::T633]) (.node (657,[h15::T661,c20::T780,b0::c0::c25::T340,b0::c0::d0::h5::T181,d0::e0::u3::T164]) .nil .nil) (.node (659,[b0::r0::T498,b0::z0::T534,b0::c0::d0::t13::T85,b0::f3::T531,b0::d3::T546,c0::e0::T643]) .nil .nil))) (.node (664,[x0::b0::a3::T245,x0::T754,h2::c0::v21::T245,b0::g10::T436,b0::c0::e0::t5::T195,b0::c0::e0::u4::T184,[b0,c0,e0,a1,g0,f0,o6],d0::k0::T621]) (.node (662,[j0::c0::d0::e0::T128,j0::c0::d0::h5::T179,j0::z2::T572,b0::z0::T439,b0::c0::l12::T245,[b0,c0,d0,e0,g0,f0,q32],b0::d0::y5::T371,s2::T777,c0::c2::T518,[c0,d0,e0,g0,f0,y2,u2],c0::d0::m0::T200]) (.node (661,[j0::d4::T436,[x0,c0,d0,e0,g0,q0,m6],b0::c0::w31::T245,y1::T777,c0::f28::T556,c0::d0::k0::T340,h1::T465]) .nil .nil) (.node (663,[w9::T648,j2::j0::T444,j2::j0::T502,h1::c0::d0::e0::T222,m5::T785,t0::d0::e0::u0::T164,j3::T767,z0::c0::e0::T402,[c0,d0,f1,e0,g0,q0,g1],[c0,d0,e0,g0,q0,f0,i9],d0::e0::T384]) .nil .nil)) (.node (666,[b0::y3::T575,t0::T754,z3::T793,c0::d0::n4::T324]) (.node (665,[j0::T735,n20::T690,[h2,c0,d0,e0,g0,o34,f0],[b0,c0,d0,e0,g0,m6,o17],b0::d0::q3::T327,h3::T739,c0::k2::d0::u8::T85,b0::d0::e0::z23::T0]) .nil .nil) (.node (667,[j0::T750,x0::c0::d0::e0::m0::T8,b0::t4::T572,b0::c0::d0::e0::k7::T59,b0::d0::e0::T423,c0::d0::k0::T324]) .nil .nil))))
def R6_108 : CT := .node (652,[h0::T785,p0::T686,x0::r0::T556,x0::T756,[b0,c0,d0,e0,g0,n24,f0],b0::c0::h4::T358,b0::d0::e0::T394,b0::d0::e0::g0::i6::T74,c0::d0::u0::T413,e25::T436,c0::T596]) S6_40 S6_41
def S6_42 : CT := (.node (676,[b0::d0::T623,b0::d0::e0::d17::T0]) (.node (672,[v1::T767,y20::T673,[b0,c0,d0,e0,g0,v35,f0]]) (.node (670,[l0::T793,t2::T785,b0::t0::T601,b0::t4::T436,b0::z0::c0::T406,b0::z3::d0::e0::T204,b0::c0::z4::T365,b0::c0::d0::f1::g0::T71,b0::c0::d0::e0::j1::T83,[b0,c0,d0,e0,g0,t6,z5],b0::T784,b0::c0::T271]) (.node (669,[x4::T746,h1::c0::d0::e0::m0::T59,v1::T801,b0::c0::c9::T245,b0::c0::d0::l5::T184,b0::y3::T533,t0::d0::e0::T385,j3::T756,z0::c0::T619,c0::d0::f1::e0::m0::T7]) .nil .nil) (.node (671,[j0::r0::T503,j0::g4::T436,b0::c0::d0::h10::T85,b0::c0::d0::e10::T85,b0::T760,b0::s4::T543,c0::q1::T524,c0::q1::T530,c0::q1::T572,c0::m4::e0::g0::q0::T51,T730]) .nil .nil)) (.node (674,[l2::T786,[b0,c0,d0,e0,g0,f0,d33],t0::c0::q1::T290,c3::T742]) (.node (673,[j0::c0::d0::e0::T180,b0::c0::o35::T245,b0::c0::d0::e0::s28::T0,b0::c0::T623]) .nil .nil) (.node (675,[j0::T778,v1::T798,b0::c0::d0::f1::T149,c0::d0::k5::T340,d0::e0::o2::T135,T497]) .nil .nil))) (.node (680,[n2::T710,m5::c0::d0::m0::T164,b0::c0::d0::c33::T129,s2::T767,r0::T739]) (.node (678,[j0::i0::T572,v1::T756,z0::T750,c0::d0::e0::n5::T164]) (.node (677,[r2::T693,n2::T687,l0::T713,b0::r0::T545,b0::c0::n28::T245,b0::c0::d0::r4::T137,c0::d0::m0::p6::T151]) .nil .nil) (.node (679,[f2::T649,x0::T659,x0::b0::j3::T245,g3::i0::T556,b0::v0::T471,b0::c0::d0::T306,y1::T767,c0::d0::k0::T323]) .nil .nil)) (.node (682,[x3::T698,h1::y3::T556,p12::T661,p0::b0::c0::d0::l5::T4,[b0,c0,y4,e0,g0,f0,g18],b0::c0::T624,[b0,d0,j1,g0,f0,x5,w0],t0::T738]) (.node (681,[j0::T742,[j0,c0,d0,e0,g0,i34,f0],p2::T717,h2::T729,m25::T763,t0::T732,c0::d0::f1::e0::o2::T7,c0::d0::k5::T324,c0::d0::y5::m0::T201,c0::d0::m0::a1::T197]) .nil .nil) (.node (683,[r2::T708,j10::T661,[b0,c0,s4,d0,e0,g0,u32],b0::d0::e0::u3::T201,b0::d0::e0::p29::T189,c0::b3::T556]) .nil .nil))))
def S6_43 : CT := (.node (692,[j0::T789,b0::b17::T572,b0::u13::T436,b0::c0::c27::T245,[b0,c0,d0,e0,g0,f35,f0],c0::d0::e0::m0::o8::T0]) (.node (688,[h1::y3::T540,v2::T710,b0::c0::T617,b0::d7::T528,c0::j7::T556,j0::T437]) (.node (686,[j0::c0::d0::T334,j0::c0::e0::g0::f0::T82,z6::c0::d0::e0::m0::T20,q18::T747,b0::z11::T436,b0::c0::b1::T282,b0::c0::d0::e0::p29::T0,s2::T756]) (.node (685,[r2::T767,b0::c0::i0::T341,[b0,c0,d0,e0,g0,m6,i1],b0::c0::d0::n5::T203,b0::c0::d0::j1::T183,b0::m3::T533,y1::T756,c0::d0::h5::T184]) .nil .nil) (.node (687,[w11::T661,h0::T715,k22::T661,j0::r0::T518,j0::T776,x0::c0::T604,b0::s2::T476,b0::n23::T473,b0::c0::d0::l5::T164,[b0,c0,d0,m0,g0,y6,f0],b0::d0::f1::q5::T100,c0::k2::T581]) .nil .nil)) (.node (690,[h0::T650,k19::T779,b0::n30::T436,b0::c0::d0::e0::r29::T0,[b0,d0,e0,g0,f0,w0,d11]]) (.node (689,[h1::b0::y3::T296,f7::b0::T559,n0::T785,v0::T793,c0::q1::T543,c0::b3::T540,c0::i0::d0::e0::T120,c0::c25::e0::g0::q0::T34]) .nil .nil) (.node (691,[r2::T756,h0::T746,b0::c0::d0::r5::T188,b0::c0::e0::g0::c5::T40,b0::d0::j4::T353]) .nil .nil))) (.node (696,[b0::v0::T528,b0::c0::d1::T257,b0::c0::d0::s0::T97,[b0,c0,d0,e0,g0,s6,w0],c0::d0::m0::T207]) (.node (694,[j0::T706,h2::T748,b0::c0::d6::T262,b0::c0::d0::T315,c0::j7::T540,c0::d0::y4::T340,c0::d0::e0::a1::T160]) (.node (693,[z6::b0::c0::d0::m0::T59,x0::c0::r4::T324,[b0,c0,d0,e0,g0,f0,d11],b0::T790,t3::T736,c0::m4::T559,c0::d0::k5::T323]) .nil .nil) (.node (695,[[j0,c0,e0,g0,f0,c1,e5],j0::d0::T640,l0::T676,b0::b17::T436,b0::c0::o10::T245,b0::c0::d1::v5::T171,b0::c0::j7::T296,b0::y3::T560]) .nil .nil)) (.node (698,[j0::c0::T586,b0::c0::d0::e0::o20::T0,b0::g5::T572]) (.node (697,[s18::c0::T522,b0::c0::d0::f1::T101,b0::c0::d0::e0::T122,i22::d0::e0::T426,c0::c2::T519,c0::d1::T537,c0::d0::s0::T322,c0::T796]) .nil .nil) (.node (699,[b0::c0::d0::d30::T85,b0::q4::T574,[c0,d0,e0,g0,q0,f0,x10],c0::e0::j1::g0::q0::T22]) .nil .nil))))
def R6_109 : CT := .node (684,[j0::d0::e0::g0::T228,l0::b0::c0::d0::T128,[n0,b0,c0,d0,e0,g0,e6],p2::T661,b0::c0::d0::e0::g12::T0,c0::d0::e0::n5::T131]) S6_42 S6_43
def R6_110 : CT := .node (668,[[b0,c0,d0,e0,g0,y35,f0],b0::d0::e0::m0::T140,b0::d0::e0::s1::T189,c0::c2::T569,c0::d0::f1::T389,p0::T465]) R6_108 R6_109
def S6_44 : CT := (.node (708,[b0::z4::T572,s11::T436]) (.node (704,[q18::T758,b0::c0::d0::i16::T85,v1::T534,T703]) (.node (702,[h1::T745,j30::T661,b0::c0::T507,b0::c0::d0::l10::T85,b0::c0::d0::a11::T85,[b0,c0,d0,e0,g0,e1,x32],b0::d3::T559,b0::m3::d0::e0::g0::T29]) (.node (701,[l0::T739,b0::t0::T516,b0::c0::g5::T245,b0::c0::d0::y4::T203,b0::c0::d0::v5::T171,b0::c0::d0::a1::T170,b0::d0::f1::e0::T214]) .nil .nil) (.node (703,[b10::T648,n20::T661,b0::d0::f1::T370,i4::T761,c0::d0::h5::T164]) .nil .nil)) (.node (706,[l1::j0::T437,h20::T688,b0::c0::d0::h27::T85,r0::T752]) (.node (705,[b0::r0::T447,b0::z0::T506,b0::e15::T436,c0::e0::m0::j1::T166,b0::d0::e0::T241]) .nil .nil) (.node (707,[[j0,c0,d0,e0,g0,f0,k6],n1::T763,x0::T695,b0::c0::c27::T258,b0::c0::d0::j28::T85,b0::q4::T522,c0::d0::e0::m0::r11::T0,c0::e0::a1::g0::q0::T51]) .nil .nil))) (.node (712,[g21::T661,d2::T729,b0::r13::T436]) (.node (710,[j0::T712,j0::v3::T436,x0::T655,b0::c0::y26::T245,e25::T749,T468]) (.node (709,[j0::i4::T465,j0::c0::x6::T245,p0::T745,i21::T661,l2::T744,l2::T747,l2::T779,n0::d3::T556,b0::t0::T483,i4::T498,T788]) .nil .nil) (.node (711,[h1::T710,b0::y28::T522,b0::z0::T473,b0::c0::d1::d0::e0::T30,b0::c0::z4::T245,b0::c0::r4::T363,b0::m3::T560,[b0,d0,e0,g0,w0,w1,c1]]) .nil .nil)) (.node (714,[b0::c0::i0::T289,b0::c0::d0::d30::T98,b0::c0::d0::e0::u0::T6,[b0,c0,a1,g0,f0,c1,i1],b0::T610]) (.node (713,[j0::c0::T592,j0::b1::T572,b0::m13::T436,b0::c0::t7::T245,b0::c0::x6::d0::k30::T0,b0::d0::e0::b24::T171,c0::e0::T645]) .nil .nil) (.node (715,[j0::c0::d0::T307,l2::c0::d1::T272,n0::d3::T540,b0::d0::f24::T316,c0::d0::u5::e0::k20::T0,c0::d0::e0::h5::T138,d0::f1::e0::u3::T164]) .nil .nil))))
def S6_45 : CT := (.node (724,[h1::b0::c0::y4::T114,x0::T694,n0::T715,g31::T661,b0::w5::T493,b0::e29::T436,c0::i0::T600,c0::e20::T245,c0::d0::m0::T239]) (.node (720,[v1::c0::d0::x24::T85,b0::T721,b0::c0::m10::T245,b0::c0::b1::T341,b0::c0::d0::e0::j1::T29,b0::c0::d0::e0::r6::T0,b0::c0::d0::r5::T181,b0::c0::j27::T324,b0::d0::e0::j1::T189,v0::T739,c0::d0::f1::m0::T200,[b0,d0,g0,f0,x5,w0]]) (.node (718,[p0::T710,l2::T728,f7::b0::c0::n27::T85,b0::c0::t32::T245,[c0,d0,m0,g0,f0,q2,i1]]) (.node (717,[j0::T762,a20::c0::e0::j1::T166,d2::c0::T626,v1::d0::x24::T353,b0::p16::T436,b0::r3::T583,[b0,c0,d1,e0,g0,e1,q6],b0::c0::d0::e0::l7::T13,[b0,c0,d0,e0,g0,k34,f0],b0::m3::T523,b0::d0::e0::r6::T189,b0::d0::e0::c4::T183,b0::T259]) .nil .nil) (.node (719,[n9::T717,j0::b5::T436,[j0,c0,d0,e0,g0,f0,o9],b14::T661,b0::c0::k25::T364,[b0,c0,d0,e0,a1,g0,v33],c0::l14::T556,c0::d0::e0::v11::T189,b0::h24::T245,m25::T436]) .nil .nil)) (.node (722,[n9::T661,j0::T673,x4::T741,h1::T702,b0::c0::q4::T370,b0::c0::m3::T262,b0::c0::d1::T249,b0::c0::d0::p4::T100,b0::c0::d0::T311,b0::c0::T588,b0::c0::d0::h5::T185,b0::c0::y4::T316,b0::d0::h4::T353,c0::d0::f1::T391,c0::d0::e0::c4::T164,d0::e0::r14::T189]) (.node (721,[b0::t15::T436,b0::z0::T522,d0::f1::e0::T384]) .nil .nil) (.node (723,[a0::T690,b4::T716,v2::T765,b0::b5::T494,b0::T755,b0::T763,[b0,c0,d0,e0,g0,c5,k1],[b0,c0,d0,e0,g0,k7,c1],[b0,c0,d0,e0,g0,e1,q6],T690]) .nil .nil))) (.node (728,[j0::T718,j0::T782,c12::T734,n0::T746,b0::r0::T489,b0::r0::d0::T311,b0::r0::T588,b0::t4::T457,b0::c0::q4::T262,b0::c0::d0::f1::T111,b0::c0::d0::e0::t6::T83,[b0,c0,d0,e0,f0,m7,i1],c0::d0::e0::m0::T161]) (.node (726,[l0::T671,[b0,c0,d0,e0,g0,f0,w32],b0::c0::T637,c0::m4::T570,T759]) (.node (725,[j2::T708,j0::b0::c0::T370,j0::c0::d0::e0::p5::T0,j0::d0::T639,d2::T748,b0::r0::c0::T311,b0::n3::T449,b0::c0::i5::T294,b0::c0::d0::T314,b0::q4::T591,t11::T756,w19::T436,c0::d0::e0::r14::T0]) .nil .nil) (.node (727,[j2::T767,j0::n0::T495,l2::T758,l0::T752,d2::j3::T436,d2::z0::T493,b0::c0::z21::T245,[b0,c0,d0,e0,g0,i35,f0]]) .nil .nil)) (.node (730,[[b0,c0,e0,g0,c5,f0,a18],b0::d0::h29::T353,b0::d0::e0::T424,z0::T774,i4::c0::e0::T391,[c0,d0,m0,g0,f0,o0,i1]]) (.node (729,[p0::T702,b0::c0::d0::e0::g9::T0,b0::c0::d0::h5::T201,b0::d0::T637,c0::m1::T556,c0::d0::m0::e2::T203]) .nil .nil) (.node (731,[b34::T739,b0::r0::T440,b0::T772,[b0,c0,d0,e0,g0,f0,m30],b0::i0::T528,j0::T508]) .nil .nil))))
def R6_111 : CT := .node (716,[j0::T743,[j0,d0,e0,g0,f0,w0,o9],b0::T722,b0::h3::T440,b0::T757]) S6_44 S6_45
def S6_46 : CT := (.node (741,[j0::x4::T436,b0::s2::T483,c0::d0::e0::f6::m0::T12,m4::T801,d0::e0::h6::T412]) (.node (737,[b8::T661,b0::c0::v4::T332,b0::c0::d0::e0::p6::T7,b0::c0::d0::e0::T145,b0::i0::s4::T245,b0::d0::q3::T351,c0::d0::e0::w2::T169,c0::e0::g0::q0::T22]) (.node (735,[h8::T661,l1::T656,g13::T661,j0::c0::T596,b0::q29::T436,b0::c0::o25::T245,b0::c0::d0::e0::q31::T0,b0::c0::d0::e0::T176,b0::d3::T570,b0::d0::e0::h7::T189,c0::m1::T540]) (.node (734,[b0::d0::e0::t5::T189]) .nil .nil) (.node (736,[b0::e35::T436,b0::g16::T436,b0::d0::e0::n7::p24::T0]) .nil .nil)) (.node (739,[l2::l0::T436,b0::o12::T436,b0::z0::T591,b0::c0::t18::T245,b0::c0::p18::T245,b0::d3::d0::e0::g0::T19,[b0,d0,e0,g0,f0,s6,w0]]) (.node (738,[x0::T716,b0::c0::d0::e0::j1::T8,b0::c0::T550]) .nil .nil) (.node (740,[h2::c0::e0::T405,b0::t0::T553,b0::c0::y26::T255,b0::c0::d0::e0::u0::T2,c0::c2::T581]) .nil .nil))) (.node (745,[b0::v0::T447,b0::v16::T436,T652]) (.node (743,[f2::j0::T451,h1::b0::y3::T305,[b0,c0,d0,e0,g0,f0,q13],b0::c0::d0::g0::t6::T41,d0::e0::g0::q0::T231,c0::e0::m0::T166]) (.node (742,[b0::c0::d0::y5::T184,b0::c0::d0::e0::n7::T57,b0::c0::d0::e0::T182,n1::T572,b0::a22::T245]) .nil .nil) (.node (744,[h0::T741,j0::h1::T465,b0::r0::T550,c0::m4::T556,c0::d0::e0::h6::T164]) .nil .nil)) (.node (747,[n0::c0::T554,[b0,c0,d0,e0,g0,f0,t10],b0::j6::T522,r0::c0::m4::T340,b0::T435]) (.node (746,[r2::T695,h1::T765,b0::t3::T454,b0::r0::d0::e0::u0::T2,b0::c0::d0::v5::T194,v0::T752,i4::T768,c0::d0::e0::g0::q0::T49]) .nil .nil) (.node (748,[b0::y31::T436,b0::c0::d0::e0::g0::T28]) .nil .nil))))
def S6_47 : CT := (.node (757,[w18::T661,b0::d3::d0::e0::n12::T0,t0::T736]) (.node (753,[p0::T765,b0::v14::T436,b0::c0::d0::e0::j1::T4,b0::c0::d0::e0::b7::T0,b0::c0::d0::e0::h7::T8,[b0,c0,d0,g0,f0,w3,i1],b0::d3::T556,b0::d0::k0::T338]) (.node (751,[j0::p0::T465]) (.node (750,[x0::T667,b0::c0::b1::T263,b0::d0::e0::b7::T189,b0::d0::e0::h7::T212,[b0,d0,g0,f0,w0,w3,i1],c0::m4::T540,c0::d0::e0::m0::T159,c0::d0::e0::g0::q0::T38,b0::d0::u5::T100]) .nil .nil) (.node (752,[j0::c0::d0::T330,j0::c0::d0::e0::T185,l0::T664,d2::c0::j7::T245,a21::T661,c0::d0::e0::m0::T193]) .nil .nil)) (.node (755,[h1::T734,b0::c0::d0::v5::T195,c0::g5::i0::T286,c0::q1::T518,a20::T494]) (.node (754,[j0::T730,c0::d0::e0::g0::w6::T59]) .nil .nil) (.node (756,[j0::d0::e0::g0::T235,[b0,c0,d0,e0,g0,f0,f27],[b0,c0,d0,g0,f0,x5,f12],c0::d0::e0::m0::T179]) .nil .nil))) (.node (761,[a0::T661,j2::T683,c0::q1::T569,T661]) (.node (759,[j0::T783,l2::r3::T436,b0::c0::t32::T309,b0::c0::d0::e0::y6::T57,b0::d3::T540,c0::b1::T600]) (.node (758,[a0::T717,l2::T727,[b0,c0,d0,e0,g0,f0,f18],c0::k2::d0::e0::T149,b0::q4::T361,T717,s2::T506]) .nil .nil) (.node (760,[h0::T651,b0::d0::e0::d17::T171,c0::d0::e0::g0::x14::T51]) .nil .nil)) (.node (763,[h0::T648,b0::c0::e0::g0::c5::T57,b0::c0::e0::g0::k7::T51,b0::c0::e0::g0::e1::T50]) (.node (762,[p0::T734,[b0,c0,d0,e0,g0,t31,f0]]) .nil .nil) .nil)))
def R6_112 : CT := .node (749,[b0::c0::b1::T289,b0::c0::j7::T305,b0::y3::T577,f21::T758,d0::e0::m0::T420,[b0,d0,e0,g0,f0,d24]]) S6_46 S6_47
def R6_113 : CT := .node (733,[h0::T684,j2::T756,j0::c0::T565,b0::z0::T450,b0::w5::c0::d0::f1::T0,b0::c0::j17::T245,b0::c0::d0::h29::T85,[b0,c0,d0,e0,g0,f0,i36],b0::T785,d0::f1::e0::o2::T135,c0::f1::T386]) R6_111 R6_112
def R6_114 : CT := .node (700,[j0::T689,l2::c0::l4::T344,b0::c0::d1::d0::v5::T11,b0::c0::z33::T245,[b0,c0,d0,e0,g0,l21,f0],[b0,c0,d0,e0,g0,g6,i1],b0::c0::T615,c0::c2::T564,c0::d0::y4::T324]) R6_110 R6_113
def R6_115 : CT := .node (636,[b0::c0::d0::l5::T169,b0::c0::d0::T400,b0::d0::e0::f6::T140,c0::m4::d0::e0::T150,c0::d0::e0::w2::T161,[b0,d0,e0,g0,w0,q6],T774]) R6_107 R6_114
def S6_48 : CT := (.node (772,[b0::c0::m4::T316,b0::c0::x6::T267,b0::T746,b0::c0::T636,[y1,c0,d0,e0,g0,f0,h13],c0::d0::m0::T137,c0::T630]) (.node (768,[j0::b0::T638,j0::T787,j0::c0::d0::h5::T184,b0::T720,b0::n3::T530,b0::n3::T572,b0::m22::T436,b0::c0::j6::T262,b0::c0::q4::T358,b0::c0::d0::T299,b0::c0::T566,c0::d0::e0::n6::T164]) (.node (766,[b0::c0::d0::y5::T131,b0::b1::T528,c0::d0::e0::T400,c0::d0::r5::T164]) (.node (765,[b0::c0::d0::e0::j29::T0,[b0,c0,d0,e0,g0,f0,z31],b0::q4::T638,b0::m3::T577,b0::d0::p4::T353,b0::d0::s0::T350,b0::d0::e0::g0::f0::T66,c0::z2::T537,c0::d0::e0::g0::a2::T62]) .nil .nil) (.node (767,[f2::T767,h0::T701,b0::h3::T439,b0::r3::d0::e0::r6::T0,b0::d0::q5::T370,[c0,d0,e0,g0,f0,u2,e9],j0::T464,d2::T465,T731]) .nil .nil)) (.node (770,[n0::T684,b0::r3::T549,b0::c0::r21::T245,[b0,c0,d0,e0,g0,d27,f0],b0::d1::T534,b0::d0::s0::T319,c0::d0::e0::w2::T184]) (.node (769,[o18::T661,x0::T792,b0::b5::T528,b0::c0::b1::s4::T85,b0::k2::T572,[b0,d0,e0,g0,t6,f0,d24],b0::e0::g0::e1::T232,q20::T440,c0::d0::u5::T131]) .nil .nil) (.node (771,[j0::b0::T495,d2::c0::e0::T405,b0::v0::T440,b0::r0::T479,b0::n3::T436,b0::c0::l4::t13::T85,b0::d0::e0::b7::j24::T0,t0::T792,i4::T753]) .nil .nil))) (.node (776,[l1::T717,b0::q29::T486,T672]) (.node (774,[j0::m5::T436,b0::c0::v8::T245,b0::c0::l22::T245,c0::d0::e0::m0::n6::T0]) (.node (773,[f2::T756,j0::c0::T582,b0::c0::T534,b0::c0::T275,b0::d0::e0::h7::T77,b0::T590]) .nil .nil) (.node (775,[b0::c0::d0::e0::r7::T0]) .nil .nil)) (.node (778,[a19::T661,b0::x13::T436,b0::f3::T546,b0::d0::e0::g0::t6::T46,b0::e0::h7::g0::p27::T46,c0::d0::e0::o2::n10::T0,b0::c0::d0::o30::T0]) (.node (777,[b0::c0::d0::e0::l7::T82,[b0,c0,d0,e0,g0,q6,c1],d0::e0::a1::T412,T680]) .nil .nil) (.node (779,[l1::T661,b0::r0::T534,b0::c0::d0::e0::z20::T0,[b0,c0,d0,e0,g0,y7,f0],i4::T777,T675,b0::d0::e0::j24::T0,[c0,d0,e0,g0,y33,f0]]) .nil .nil))))
def S6_49 : CT := (.node (789,[s13::T652,z1::T708,r0::c0::T619,c0::d1::T535,c0::d0::s0::T320,c0::d0::f1::T390,T795]) (.node (784,[b0::c0::i0::h27::T85,b0::d0::a1::T423,c0::d0::x19::T363,c0::d0::k0::T388,v1::T591]) (.node (782,[n1::T771,b0::r0::T439,[b0,c0,d0,e0,g0,f0,o32],b0::c0::l4::T363,b0::r0::T258,b0::T536]) (.node (781,[j0::t2::T436,n0::T741,b0::l15::T436,b0::c0::d0::f1::T183,b0::c0::d0::e0::j1::T56,b0::c0::d0::e0::T175,[b0,c0,e0,h7,g0,p27,f0],[c0,q1,d0,e0,g0,f0,k6],c0::i0::T537]) .nil .nil) (.node (783,[h2::T775,b0::c0::d0::e0::b7::T4,b0::d0::e0::u0::T177,b0::d0::e0::g0::T241,r0::c0::e0::T402,d0::e0::T644,d0::q3::T340]) .nil .nil)) (.node (787,[x3::T725,j0::T703,j0::d0::e0::j1::T161,b0::c0::d0::T406,b0::d0::q3::u8::T85,c0::d0::e0::h5::T181]) (.node (786,[g22::T724,j0::c0::d0::h5::T164,j30::T766,b0::n3::T543,[b0,c0,d0,e0,g0,f0,v7],[b0,c0,d0,e0,g0,o0,s6],j3::T792,c0::d0::T619]) .nil .nil) (.node (788,[p3::T682,p3::T722,x3::T724,k19::d0::T640,[b0,c0,d0,e0,g0,x32,a5],b0::d0::f1::e0::u0::T10,b0::d0::e0::g0::u6::T46,[c0,d0,e0,h6,g0,q0,o0],c0::d0::e0::w2::T164,[b0,c0,d0,e0,g0,u32],[b0,d0,e0,g0,g6,w0],i22::T584]) .nil .nil))) (.node (793,[l2::T742,n0::c3::T436,b0::w16::T436,b0::c0::d0::e0::x26::T0,[b0,c0,e0,b7,g0,l27,f0]]) (.node (791,[x4::T713,z1::T767,g3::b0::T559,k19::c0::T586,b0::c0::T554,b0::c0::y4::r10::T85,b0::e0::j1::c4::T166,c0::d0::e0::h21::T189,T669]) (.node (790,[v6::T725,b0::r0::c0::T406,c0::q1::T519]) .nil .nil) (.node (792,[j0::T788,z6::T724,b0::c0::p32::T245,b0::c0::d0::r5::T201,c0::d0::e0::q0::T26]) .nil .nil)) (.node (795,[b0::u10::T436,b0::y11::T436,b0::d0::e0::g0::s3::T46]) (.node (794,[g24::T661,y20::T661,b0::c0::d0::m26::T85,b0::c0::d0::e0::T186,b0::c0::d0::e0::e7::T57,c0::d1::T547,c0::d0::e0::m0::T160,c0::d0::e0::n7::T164,j0::T483,c0::u14::T245,T791]) .nil .nil) (.node (796,[q7::T661,h0::T688,[j0,c0,e0,g0,f0,c1,w4],i22::T767]) .nil .nil))))
def R6_116 : CT := .node (780,[b0::c0::i0::T257,[b0,c0,d0,e0,g0,f0,h31],c0::d0::e0::T402,c0::d0::m0::g0::e1::T63]) S6_48 S6_49
def S6_50 : CT := (.node (805,[s13::T661]) (.node (801,[b2::T650,n2::T767,[b0,c0,d0,j1,g0,x5,k1],b0::c0::d0::n7::T203,[b0,c0,e0,g0,l27,f0],[b0,d0,e0,g0,e1,g32],b0::e0::g0::p27::T46,c0::d0::t9::T85]) (.node (799,[l2::T776,z6::T686,x0::b0::r0::T332,b0::c0::t26::T245,b0::r4::T353]) (.node (798,[g3::T785,b0::T771,b0::d0::e0::p24::T184,r0::T750,c0::d0::e0::o2::T151,[b0,c0,e0,g0,r27,f0]]) .nil .nil) (.node (800,[j0::T656,l0::T714,[b0,c0,d0,e0,g0,f0,b31],e22::T756,i4::T798,c0::d0::e0::m0::n7::T0]) .nil .nil)) (.node (803,[[j0,c0,d0,e0,g0,o0,k1],n1::T749,b0::u23::T436,[b0,c0,d0,e0,g0,f0,z32],i4::T756]) (.node (802,[s19::c0::d0::T330,i22::T756,c0::d0::m0::g0::T239,T698]) .nil .nil) (.node (804,[n0::T701,[b0,m3,d0,e0,g0,t17,f0],b0::d6::T572,[b0,c0,e0,g0,p27,f0]]) .nil .nil))) (.node (809,[j0::s5::T436,v2::T767,v1::T784,b0::d0::q3::T362,[c0,c2,d0,e0,g0,f0,o6]]) (.node (807,[j0::f7::T436,v2::T708,n2::T756,n0::c0::T523,b0::c0::b1::T315,b0::c0::d6::T245,b0::c0::d0::g0::e1::T41,c0::d0::f1::T385,c0::d0::e0::j1::T163,j0::T589,T679]) (.node (806,[h0::T793,j0::T690,q18::T762,v1::d0::e0::T423,b0::c0::i0::T249,b0::c0::d0::e0::b27::T0,b0::T764,[b0,c0,d0,e0,g0,f0,b21]]) .nil .nil) (.node (808,[n0::c0::d0::e0::T120,b0::o24::T436,c0::d0::e0::f6::T132,b0::r0::T309,T660]) .nil .nil)) (.node (811,[x1::T648,c12::T756,m5::c0::d0::T413,c0::j7::T599,c0::d0::e0::w28::T164,c0::d0::e0::g0::y6::T20,p19::T436,T699]) (.node (810,[b0::t0::T454]) .nil .nil) (.node (812,[b0::r0::i0::T249,[b0,c0,d0,e0,g0,i6,o0]]) .nil .nil))))
def S6_51 : CT := (.node (821,[z1::i0::T559,b0::f3::T559]) (.node (817,[b0::z0::T475,b0::c0::d0::e0::x17::T0,s2::T784,c0::d0::e0::l5::T164,[c0,d0,e0,m0,g0,y6,f0],b0::c0::r4::T98]) (.node (815,[v2::T756,n0::T709,b0::c0::b1::T257,b0::c0::d18::T245,b0::f3::d0::e0::T129]) (.node (814,[z7::T661,j0::b0::c0::k0::T123,d2::T687,[b0,c0,d0,e0,g0,f0,p31]]) .nil .nil) (.node (816,[b0::c0::T575,b0::y3::T524,b0::y3::T530,b0::y3::T572,b0::d0::f1::T353,s2::c0::c9::T245,y1::T784,c0::b1::T537,b0::d0::e0::T234]) .nil .nil)) (.node (819,[a0::T677,f7::b0::T456,n2::T754,l0::T750,b0::t3::T542,b0::v0::T534,b0::p23::T475,b0::t4::T492,b0::s5::T472,b0::r3::T636,b0::c0::T506,b0::T749,[b0,c0,d0,e0,g0,f0,a32],b0::c0::e0::u4::T203,b0::d1::d0::v5::T189,T677]) (.node (818,[j0::c0::s4::T343,b0::h36::T436,b0::e26::T553]) .nil .nil) (.node (820,[j0::c0::T517,d0::s0::T631,d0::e0::g0::q0::T224]) .nil .nil))) (.node (825,[b0::n34::T436,b0::r0::T506,b0::i4::T491,b0::c0::i5::T286,b0::T741,c0::z4::d0::x19::T85,j0::T553]) (.node (823,[n1::c0::T607,z6::c0::d0::e0::m0::T59,c0::k4::T556,c0::d0::e0::T382,c0::d0::T631,T800]) (.node (822,[[z6,b0,c0,d0,e0,g0,p33],b0::y23::T436,b0::c0::i0::d0::i30::T0,b0::c0::d14::T245,b0::c0::d1::T292,b0::c0::d0::s0::T149,b0::c0::d0::v5::T189,b0::c2::T572,c0::d0::q28::T340]) .nil .nil) (.node (824,[h1::T693,t2::T793,b0::c0::d0::e0::k26::T0,[b0,c0,d0,e0,g0,f0,j31],b0::c0::d0::l5::T203,b0::d0::e0::g20::T189,[b0,d0,e0,g0,f0,w0,w1],[c0,d0,e0,g0,q0,t31,u2],b0::c0::d0::u29::T0]) .nil .nil)) (.node (827,[l2::c0::d0::T307,b0::c0::d0::e0::g20::T0,b0::c0::T574,c0::i20::T559]) (.node (826,[j0::c0::T567,z6::b0::c0::j27::T85,b0::j15::T436,b0::a22::T560,c0::b1::d0::m0::T145,d0::s0::e0::m0::T169,d0::e0::m0::g0::T224,[c0,d0,e0,g0,g34,f0]]) .nil .nil) (.node (828,[h0::j0::T503,j0::T652,[j0,c0,d0,e0,g0,f0,o6],l2::T743,b0::c0::d1::d0::v5::T31,b0::c0::z4::T294,c0::d0::e0::w27::T0]) .nil .nil))))
def R6_117 : CT := .node (813,[h0::T713,s18::b1::T522,h2::T761,[b0,d0,e0,g0,f0,w0,e17]]) S6_50 S6_51
def R6_118 : CT := .node (797,[l1::T675,j0::n0::T572,z1::T756,b0::c0::d0::e0::u6::T31,i4::c0::d1::T324,i4::T767,i4::c0::T605,[c0,d0,e0,m0,g0,f0,x31]]) R6_116 R6_117
def S6_52 : CT := (.node (837,[h0::T739,p0::T708,b0::t0::c0::d0::T120,b0::c3::T436,b0::c0::d0::e0::b24::T0]) (.node (833,[f11::T661,x0::T721,n0::T688,b0::r0::T574,b0::d0::e0::g0::k7::T46,[b0,d0,e0,g0,f0,w0,s8],c0::q1::T581]) (.node (831,[p0::T693,b0::r0::T473,b0::n23::T436,b0::c0::d0::f1::T115,b0::T769]) (.node (830,[j0::x2::T436,j0::c0::d0::e0::T149,h1::T708,[c0,d0,e0,m0,g0,t31,u2]]) .nil .nil) (.node (832,[h1::T767,c19::T779,b0::j6::d0::s0::T100,b0::q4::d1::T353,b0::q4::T608,b0::m3::T524,b0::m3::T530,b0::m3::T572,b0::d0::h7::T419,[c0,d0,e0,g0,q0,s6]]) .nil .nil)) (.node (835,[h1::T798,b0::c0::h9::T245,b0::c0::j6::T260,b0::c0::q4::T242,b0::c0::q4::T310,b0::c0::T522,b0::c0::d0::a33::T85,[b0,c0,d0,h7,g0,f0,q30],b0::c0::l4::T336,d19::T729]) (.node (834,[f7::b0::d0::e0::u0::T27,n0::T674,b0::c3::T530,b0::c3::T572,b0::c0::d0::f1::T98,[b0,c0,d0,e0,g0,f0,s30],b0::y3::T543]) .nil .nil) (.node (836,[h1::b0::d0::T423,p0::T801,b0::c0::d5::T344,b0::c0::d0::e0::r6::T13,b0::c0::d0::e0::g0::T29,[b0,c0,d0,e0,g0,f0,s8],b0::d1::T635,b0::d0::e0::j1::T215,b0::d0::e0::h7::T208,b0::s0::T635]) .nil .nil))) (.node (841,[j0::T717,d2::d0::T627,b0::r0::T522,b0::c0::b1::T249,b0::c0::T520,b0::c0::j7::e0::a1::T31,b0::c0::j21::T245,b0::c0::d5::T261,b0::c0::d0::q26::T85,b0::c0::y4::T332,[b0,d1,d0,e0,g0,w0,q6],c0::d0::e0::o2::T169]) (.node (839,[n1::T733,h1::b0::T476,p0::T767,x0::b0::T559,b0::c0::d1::T344,b0::c0::d0::e0::j1::T13,b0::c0::d0::e0::t6::T56,b0::c0::T607,b0::m3::q8::T245,[b0,c0,d0,g0,s6,i1],[b0,c0,d0,g0,x5,k1],T723]) (.node (838,[h1::T756,b0::b1::m3::T262,b0::q4::T530,b0::q4::T572,v0::T750,d0::e0::u0::T410,u19::T436,c0::d0::e0::m0::T6]) .nil .nil) (.node (840,[b4::T678,x4::T671,h1::T670,h1::T705,f7::T688,b0::b16::T436,b0::c0::d0::u0::T149,c0::d0::h5::T203]) .nil .nil)) (.node (843,[n0::T793]) (.node (842,[p0::T798,b0::c0::d0::r5::T141,b0::d0::T635,T799]) .nil .nil) (.node (844,[b2::T684,f2::b0::c0::T254,l1::b0::T503,p3::T746,x1::T688,h0::j0::T518,j2::b0::c0::T265,j0::b0::T431,j0::T661,d2::T761,b0::c0::d1::T261,b0::c0::d0::s0::T101,[b0,c0,d0,e0,g0,w0,q6],d0::e0::m0::u0::T169]) .nil .nil))))
def S6_53 : CT := (.node (853,[b0::r0::T450,b0::c0::T591,c0::d0::q5::T390,d0::e0::g0::q0::T229]) (.node (849,[b0::c0::j19::T245,b0::c0::d0::f1::T95,[b0,c0,d0,e0,u0,g0,t33],b0::i0::T566,b0::d0::e0::f5::T189,b0::r3::T309]) (.node (847,[d2::r0::T493,b0::u21::T436,c0::m4::d0::T400]) (.node (846,[x0::T785,l0::T706,r1::T767,b0::c0::q35::T245,b0::c0::d0::e0::T121,b0::c0::d0::e0::c1::T83,t0::T772,c0::d0::e0::g0::q0::T25,c0::d0::e0::b12::T0]) .nil .nil) (.node (848,[b0::g2::T572,t0::T785,c0::d0::e0::f6::T164]) .nil .nil)) (.node (851,[b0::c0::k4::T316,b0::c0::d6::d0::e0::T5,b0::c0::T523,[b0,c0,d0,e0,g0,m36,f0],b0::c0::d0::e0::T214,b0::d0::e0::h7::T215,d0::e0::f6::T390]) (.node (850,[j0::d2::T465,j0::l3::T436,h1::T754,n0::T713,c19::T758,[b0,c0,d1,d0,e0,e1,q6],b0::c0::d5::T262,b0::c0::d0::T407,b0::m3::T543,b0::d1::T591,b0::d0::s0::T370]) .nil .nil) (.node (852,[l0::T689,r1::T756,k19::T783,b0::t16::T436,b0::n3::T518,b0::c3::T543,b0::z0::T572,b0::c0::d0::T300,b0::c0::d0::e0::T120,c0::d0::e0::h5::T185,c0::d0::e0::m0::T167,c0::d0::u0::T426,p19::T486,[c0,d0,e0,g0,q0,t31]]) .nil .nil))) (.node (857,[w19::h1::T483,p0::T754,b0::p23::T436,b0::c0::d0::e0::g0::T15]) (.node (855,[b2::T741,j0::z0::T491,j0::c0::T630,x4::b0::c0::d0::e0::T30,x0::T678,b0::h3::T505,b0::y22::T436,[b0,t4,c0,d0,e0,g0,o6],b0::z0::c0::d0::f1::T7,b0::T733,b0::c0::g25::T245,b0::c0::o1::T344,c0::d0::e0::n7::n21::T0,b0::d0::T419,z0::T434]) (.node (854,[j0::o5::T436,[x0,b0,d0,e0,g0,y0,m6],y19::T784,[b0,c0,b1,d0,e0,g0,t6],b0::c0::d0::e0::h7::T13,b0::f3::T570,b0::i0::T534,c0::d0::e0::f6::T131]) .nil .nil) (.node (856,[h2::T768,b0::q4::T543,c0::d0::e0::g0::q0::T42]) .nil .nil)) (.node (859,[j0::T672,v1::d0::e0::j1::T189,b0::r0::T591,c0::d0::f1::t9::T85,c0::d0::e0::h5::T201,d0::e0::m0::T418]) (.node (858,[n9::T658,b0::c0::d0::y5::g0::T70,[b0,c0,d0,e0,g0,s6,k1],[b0,c0,e0,g0,f0,c1,a5],n19::T436,[b0,c0,d0,g0,f0,q30],[c0,d0,e0,m0,g0,t31],c0::T557,T496]) .nil .nil) (.node (860,[l1::T711,j0::T680,[b0,c0,d0,e0,g0,e1,m6],[b0,c0,d0,e0,g0,w12,f0],b0::c0::r4::T318,b0::d0::f1::e0::g0::T68,b0::d0::e0::n6::T161,b0::d0::g0::f0::g1::T78,[c0,d0,e0,h6,g0,q0,k1],c0::d0::e0::g0::a7::T20,[c0,d0,e0,g0,o34,f0]]) .nil .nil))))
def R6_119 : CT := .node (845,[p14::T767,j0::c0::k0::T344,p0::T756,l2::c0::T565,b0::r0::T607,b0::y28::T436,b0::z0::c0::T403,b0::w5::c0::d0::T207,b0::r3::T561,[b0,c0,b1,e0,g0,e1,c1],[b0,c0,d0,e0,r6,g0,e5],b0::T770,b0::d0::u0::g0::y0::T59,c0::m4::T344,T766]) S6_52 S6_53
def S6_54 : CT := (.node (869,[j0::T781,[p0,c0,d0,e0,g0,q0,g6],b0::c0::d0::e0::b7::T13,[b0,c0,d0,e0,g0,x32,f0],b0::c0::y4::q15::T85,b0::c0::d25::T318,y1::T763]) (.node (865,[j0::c0::d0::e0::T143,n19::c0::d0::T299,n1::c0::j6::T245,h1::T659,i19::T661,b0::v0::T506,[b0,c0,d0,e0,g0,w14,f0],c0::d0::e0::u3::T164]) (.node (863,[l1::T766,h0::T752,h1::c0::d0::e0::T240,b0::c0::d0::g0::T230]) (.node (862,[h0::T671,j0::T675,l0::T712,v1::T763,b0::c0::d0::e0::u0::T11,c0::d0::e0::m0::T184,c0::d0::e0::w2::T166]) .nil .nil) (.node (864,[b0::o4::T487,b0::o5::T472,b0::c0::T505,b0::c0::T293,b0::c0::T331,c0::T541]) .nil .nil)) (.node (867,[p0::b0::f3::T255,b0::o4::T572,b0::m24::T436,c0::d0::f1::m0::T187,b0::d0::T331]) (.node (866,[b4::T720,j0::c0::b6::T245,z35::T661,b0::o24::T457,b0::r3::T533,[b0,c0,d0,e0,g0,f0,k8],c0::d0::e0::f6::T126,c0::d0::e0::m0::g0::T19,c0::d0::e0::g0::q0::T52]) .nil .nil) (.node (868,[n0::T676,b0::c0::d0::e0::x23::T0,b0::d0::e0::u0::T213,[c0,k2,d0,e0,g0,f0,n13],[c0,d0,e0,g0,q0,f0,e6]]) .nil .nil))) (.node (873,[j0::h1::T447,p0::T683,b0::c0::d0::e0::z23::T0,b0::c0::d0::e0::i7::T57,c0::i0::T535,[c0,m4,d0,e0,g0,f0,q32],T697]) (.node (871,[b2::T651,l2::T783,b0::v0::T473,b0::j26::T436,b0::c0::T613,b0::d0::f1::e0::g0::T80,c0::d0::e0::T384]) (.node (870,[g31::T725,b0::r0::T505,b0::z0::T448,b0::z0::c0::d0::n5::T0,b0::o4::T436,s2::T763,c0::d0::e0::g0::q0::T26,b0::l4::T353]) .nil .nil) (.node (872,[b9::T661,p0::T659,b0::y1::T559,b0::i29::T436,b0::c0::d0::e0::T116,b0::c0::e0::u4::T157,b0::f3::T556,b0::i0::T554,b0::d0::e0::a1::T161,c0::d0::e0::m0::T196,x9::T436,b0::T478]) .nil .nil)) (.node (875,[h0::T653,p0::c0::d0::e0::m0::T4,b0::c0::q27::T245,[b0,c0,d0,e0,g0,e1,g6],c0::d0::x19::T85]) (.node (874,[b2::T648,j0::T669,g3::d0::e0::g0::q0::T34,l0::T673,m5::c0::d0::g0::q0::T62,n0::T739,v1::d0::e0::h7::T189,b0::d0::f1::e0::T234,c0::m4::e0::g0::q0::T36,c0::d0::e0::o2::T184,c0::d0::e0::j5::T181,[c0,d0,e0,m0,g0,f0,e6],[c0,d0,e0,h6,g0,q0,y2],x0::b0::T249,T719]) .nil .nil) (.node (876,[j12::T652,j0::T773,n0::T685,n0::T696,b0::b3::T559,c0::d0::e0::m0::T168]) .nil .nil))))
def S6_55 : CT := (.node (886,[j0::t0::T495,z6::c0::d0::e0::m0::T62,x0::b0::T558,c20::T783,b0::r3::d1::T344,b0::r3::T607,b0::c0::r4::T344,c3::d0::e0::m0::T142,i4::c0::e0::m0::T155,[c0,d0,e0,f6,m0,g0,q2],[c0,d0,e0,m0,g0,f0,a9],[c0,d0,e0,g0,f0,x5,f12],c0::d0::T386]) (.node (881,[x0::T715,x0::T720,s12::T655,b0::v0::T522,b0::c0::b1::T299,b0::c0::j6::T245,b0::d0::e0::d17::T189,c0::m4::T583]) (.node (879,[c0::d0::f1::m0::T181]) (.node (878,[[b0,c0,d0,e0,g0,f0,o36],b0::f3::T540,b0::b1::m3::T358,b0::j6::T572,c0::d0::f1::m0::T155]) .nil .nil) (.node (880,[l2::T787,x0::b0::r4::T343,l0::T718,b0::c0::d7::T344,b0::d0::q3::e0::T149,b0::d0::q5::T353,b0::d0::e0::w2::T161,c0::d0::e0::m0::T164]) .nil .nil)) (.node (884,[j0::x0::T495,j0::c0::d0::t9::T85,b0::c0::y30::T245,b0::c0::d0::e0::d17::T0,[b0,c0,d0,e0,g0,i6,k1],b0::c0::y4::T343,b0::d0::T647,[c0,d0,e0,g0,q0,g7,f0]]) (.node (883,[n1::T780,l2::b0::T495,b0::t0::T542,[b0,c0,d0,f1,e0,g0,k6],b0::c0::d0::q5::T85,b0::c0::d0::e0::h32::T0,c0::d0::e0::o2::T135,[d0,e0,m0,g0,f0,w0,a9],b0::T593]) .nil .nil) (.node (885,[j0::T698,x0::T746,b0::z0::T445,b0::c0::d0::e33::T85,b0::c0::c25::T85]) .nil .nil))) (.node (890,[u9::T648,h1::b0::y4::T353,y18::T661,b0::c0::d5::T358,b0::c0::d0::e0::l7::T57,[b0,c0,d0,e0,g0,f0,m32],b0::c0::d0::e0::T194,b0::f3::T573,b0::d3::T583,c0::d0::y5::T340,[c0,d0,e0,m0,g0,g7,f0],b0::d0::e0::T140]) (.node (888,[h0::T664,j0::w5::T436,b0::c0::e0::g0::e1::T82,b0::d0::u5::T370]) (.node (887,[j0::b0::c0::T373,d2::T768,b0::b16::T432,b0::T793,[b0,d0,e0,g0,f0,w0,q6],t0::T746]) .nil .nil) (.node (889,[h2::T777,b0::b1::T534,s2::c0::d0::e0::T182]) .nil .nil)) (.node (892,[j12::T661,p3::T663,b0::r3::T560,b0::c0::a27::T245,[b0,c0,d0,e0,g0,f0,i32],[b0,c0,d0,e0,g0,f0,y14],[b0,c0,d0,e0,g0,f0,x16],c0::d0::e0::o2::T164]) (.node (891,[j0::T660]) .nil .nil) .nil)))
def R6_120 : CT := .node (877,[v1::c0::T550,b0::v28::T508,b0::c0::d0::f1::T113,[b0,c0,d0,e0,g0,f0,t33],b0::c0::d0::l5::T157,d0::e0::m0::T412]) S6_54 S6_55
def R6_121 : CT := .node (861,[n9::T657,l19::T661,[b0,c0,d0,g0,f0,x5,c1],b0::i3::T572,c0::d0::k0::T364]) R6_119 R6_120
def R6_122 : CT := .node (829,[j0::e3::T436,n1::T770,h1::T801,x0::T682,x0::T722,[b0,c0,d0,e0,g0,f0,c36],[b0,d0,e0,c4,g0,f0,m16],c0::k4::T540,c0::d0::e0::m0::T169,c0::d0::e0::q0::y0::T31,b0::e0::c4::T166]) R6_118 R6_121
def S6_56 : CT := (.node (901,[j0::c0::v4::T245,v2::T716,[b0,c0,d0,e0,g0,f0,z5],b0::d0::f1::e0::g0::T75,b0::c0::g26::T85,b0::c0::d0::g1::T83]) (.node (897,[v12::T653,b0::c0::w26::T245,b0::c0::d0::y5::T203,[b0,c0,d0,e0,g0,t6,k1],b0::c0::d0::e0::T200,b0::c0::d0::T399,T658]) (.node (895,[j0::t3::T436,c20::T787,b0::c24::T436]) (.node (894,[s19::T661,b0::c0::m20::T245,b0::d0::e0::g0::T234]) .nil .nil) (.node (896,[h1::T655,b0::z0::T486,b0::d0::k0::T326,b0::d0::T638,c0::d0::y5::T324]) .nil .nil)) (.node (899,[j0::c0::k0::T358,n0::T671,h2::c0::d0::e0::T196,b0::x12::T436,b0::t16::T432,b0::v0::T591,b0::n3::T580,b0::c0::d0::u5::T197,b0::c0::d0::e0::l7::T65,b0::T780,c0::m4::T358]) (.node (898,[b0::c0::d0::h5::T163,b0::d0::f1::e0::u3::T7,b0::d0::q5::T327,[b0,d0,e0,g0,f0,w0,z5],c0::d0::e0::f6::m0::T5,c0::d0::e0::o2::T131,b0::g26::T353,b0::d0::d23::T85]) .nil .nil) (.node (900,[p0::T695,n0::T752,b0::c0::d0::e0::s34::T0,[b0,c0,d0,e0,g0,f0,b33],[b0,c0,d0,e0,g0,f0,c10],b0::y3::T518,c0::x6::d0::k0::T107,c0::k2::T531,T657]) .nil .nil))) (.node (905,[b0::c0::k29::T245,l2::T468,s2::T572]) (.node (903,[p0::T655,b0::c0::d0::e0::e1::T56,c0::d0::f1::T339,b0::c0::l4::T95]) (.node (902,[j0::T677,n0::T707,b0::z0::T432,b0::c0::d0::e0::m23::T0]) .nil .nil) (.node (904,[b0::c0::p32::T307,[b0,c0,e0,g0,c5,v10,f0],i0::d0::T631,b0::t23::T245,y1::T572]) .nil .nil)) (.node (907,[h2::T767,c0::d0::u5::T391,[b0,d0,e0,g0,q6,c17],b0::T625,T725]) (.node (906,[b0::c0::i0::T292,b0::c0::d0::e0::m31::T0,b0::y3::T569,d0::f1::e0::T165]) .nil .nil) (.node (908,[a0::T724,b0::c0::d0::u29::T171,c0::b1::T535,T724]) .nil .nil))))
def S6_57 : CT := (.node (917,[p0::T694,b0::c0::d0::e0::T205,b0::c0::y4::T352,c0::d0::l6::T324,c0::d0::e0::n21::T184]) (.node (913,[y13::T661,h2::T756,b0::z0::T457,b0::c0::d0::e0::T241,s11::T747,y1::T430]) (.node (911,[c0::d0::l6::T340]) (.node (910,[a0::T700,j0::T737,t8::T661,y13::T717,b0::c0::x8::T245,[b0,c0,d0,e0,g0,f0,c8],i0::d0::e0::m0::T169,T700]) .nil .nil) (.node (912,[l2::T656,v1::c0::T534,b0::c0::T500,b0::c0::d0::v5::T181,b0::d0::l5::T189,d0::f1::T325]) .nil .nil)) (.node (915,[b0::q1::T572,[b0,d0,e0,n6,g0,y0,w0],b0::d0::e0::c4::T169,T686]) (.node (914,[b0::c0::d0::e0::i31::T0,[b0,c0,d0,e0,g0,m6,c1],b0::d3::d0::T315]) .nil .nil) (.node (916,[p3::T648,b0::c0::d22::T245,b0::i0::T522,a25::T436]) .nil .nil))) (.node (921,[b0::n26::T436,[b0,c0,d0,v5,g0,f0,k18]]) (.node (919,[b0::c0::d0::e0::d32::T0]) (.node (918,[k17::T661,b0::r25::T436,b0::c3::T518,b0::c0::g5::T286,b0::T739,b0::d0::q3::T360]) .nil .nil) (.node (920,[d2::T777,c22::T754,i4::T792,c0::c2::m8::T245]) .nil .nil)) (.node (923,[j0::c0::d0::h5::T203]) (.node (922,[i25::T661,[b0,c0,d0,e0,g0,r9,f0],[b0,c0,d0,e0,g0,f0,d31],b0::c0::T610,b0::i0::T520,b0::m3::T569,y1::T448]) .nil .nil) (.node (924,[h1::T716,b0::c0::d0::e0::k20::T0,[b0,d0,e0,g0,f0,w0,w15],s24::T739,d0::f1::e0::o2::T10]) .nil .nil))))
def R6_123 : CT := .node (909,[j0::g3::T436,z6::T734]) S6_56 S6_57
def S6_58 : CT := (.node (933,[x0::T663,q18::T661,b0::r3::r4::T344,b0::c0::q27::T273,[b0,c0,d0,e0,g0,s6,p13],b0::l22::T581,v19::T733]) (.node (929,[b0::t0::T465,[b0,c0,d0,e0,g0,g6,c1],c0::e20::T530,c0::d0::e0::g0::w6::T31]) (.node (927,[x0::T684,b0::c0::h24::T245,[b0,c0,d0,e0,g0,f0,w15]]) (.node (926,[[b0,c0,d0,e0,g0,f0,h33]]) .nil .nil) (.node (928,[j0::T766,b0::c0::r18::T245,b0::c0::i0::T261,b0::c0::d1::T295,b0::c0::d0::s0::T183,[b0,c0,d0,g0,f0,x5,w0],b0::c0::e0::e2::T171,[b0,d0,e0,g0,f0,w0,a5],T597]) .nil .nil)) (.node (931,[p0::T716,b0::T786,b0::c0::l4::T318,c0::d0::e0::m0::T170,T465]) (.node (930,[b0::c0::k11::T245,b0::c0::v25::T318,t4::T740,c0::d0::e0::r14::T189]) .nil .nil) (.node (932,[b0::d0::f1::T371]) .nil .nil))) (.node (937,[k19::T661,b0::r0::T475,b0::c0::d0::e0::k33::T0]) (.node (935,[b0::c0::y4::T340,b0::y3::T519,i4::T760]) (.node (934,[k19::T717,[b0,c0,d0,e0,g0,o0,q6],b0::i0::T591,i4::T784,c0::m4::T549]) .nil .nil) (.node (936,[h0::T714,j0::c0::d0::e0::T183]) .nil .nil)) (.node (939,[j0::c0::T508,[j0,c0,d0,e0,g0,f0,x30],b0::t25::T508,b0::d0::e0::g0::y0::T49,z0::T766]) (.node (938,[x0::T741,d2::T767,[n0,b0,c0,d0,e0,g0,t6],b0::c0::d0::e0::a12::T0,[b0,c0,d0,e0,g0,t17,f0],w5::c0::m20::T245,[b0,c0,d0,e0,g0,p33]]) .nil .nil) (.node (940,[b0::c0::d0::e0::w6::T27,b0::c0::r4::T358,b0::c0::e0::g0::c5::T41,b0::d0::e0::g0::o0::T74,[b0,d0,e0,g0,w0,w1,k1],t0::T741,c0::d0::j1::w2::T183]) .nil .nil))))
def S6_59 : CT := (.node (949,[t1::T661,p3::T688,p1::T756,p0::b0::f3::T307,c0::i5::T556,l1::T465]) (.node (945,[[b0,c0,d0,e0,p6,j1,g0],y19::T436,b0::c0::d0::l5::T4]) (.node (943,[p1::T767,p0::T667,[b0,c0,d0,e0,g0,w1,k1],[b0,c0,d0,e0,g0,q6,k18],b0::d3::T549,[b0,d0,e0,g0,o6,w0]]) (.node (942,[b4::T648,k22::T765,j0::s23::T436,b0::c0::c2::T294,b0::c0::d0::h4::T131,b0::c0::d0::k0::T123,c0::d0::e0::l7::T164,b0::c0::j27::T85]) .nil .nil) (.node (944,[b4::T691,d2::T756,b0::b5::T473,b0::i4::T493,b0::T752,c0::m4::T584,c0::d0::f1::T386,c0::d0::e0::h6::T206]) .nil .nil)) (.node (947,[s18::T743,n1::d0::T608,b0::c0::d0::u25::T85,c0::l14::T245]) (.node (946,[b4::T701,t1::T717,b0::r3::T577,b0::c0::d0::u0::T183,c0::d0::m0::a1::T169]) .nil .nil) (.node (948,[r2::T666,b0::d0::e0::c4::T184,c0::d0::e0::m0::l7::T0,c0::d0::e0::g0::q0::T22,y1::T486]) .nil .nil))) (.node (953,[h0::T735,n1::r0::T487,l2::T717,c0::i5::d0::k0::T131,c0::c2::T531]) (.node (951,[p0::c0::l4::T340,t34::T661,b0::c0::x6::T344,b0::b1::T522,[b0,d0,e0,g0,w0,c1,e4],c0::d0::f1::m0::T201]) (.node (950,[h0::c0::d0::e0::T128,n1::T744,n1::T747,n1::T779,z6::T794,b0::a22::T436,b0::c0::d0::e0::x20::T0,[b0,c0,d0,e0,f0,m7,y14],b0::d6::t23::T245,z11::T734]) .nil .nil) (.node (952,[i4::T495,y3::T556]) .nil .nil)) (.node (955,[h0::T750,j0::x9::T436,h1::T792,x0::c0::d0::r5::T141,v1::d0::f1::T353,z0::c0::c2::T332,c0::i5::T540,T681]) (.node (954,[j0::x0::T572,b0::b5::T522,b0::c0::d0::y32::T85,[b0,c0,d0,e0,g0,c34,f0],[b0,c0,d0,e0,g0,c1,e4],b0::c0::d0::m0::T145,b0::q4::T592,c0::d0::e0::m0::T166]) .nil .nil) (.node (956,[j0::T697,j0::t0::T572,j0::c0::d0::T303,n1::r0::T530,p0::b0::c0::T265,l2::T661,b0::d0::e0::f0::T241]) .nil .nil))))
def R6_124 : CT := .node (941,[x7::T653,s18::T712,f7::f21::T436,b0::c0::b1::T292,b0::c0::y4::T324,b0::T796,j0::T496]) S6_58 S6_59
def R6_125 : CT := .node (925,[j0::T799,n0::T664,b0::d0::T610,[b0,d0,e0,g0,f0,w1,e4],c0::d0::e0::w2::T203,c0::d0::e0::g0::q0::T30,b0::c0::T259]) R6_123 R6_124
def S6_60 : CT := (.node (965,[j2::T650,b0::r28::T436,b0::f1::T625,y1::T749]) (.node (961,[x0::T701,c0::d0::e0::g0::t31::T84]) (.node (959,[h0::g4::T436,j0::T729,j0::a3::T436,n1::T728,x0::T691,b0::c0::x27::T245,b0::c0::f10::T245,b0::c0::d0::e0::y8::T0,b0::c0::d0::e0::T239,b0::c0::e0::k3::T171,b0::y3::T296,b0::d0::r5::T169]) (.node (958,[l0::T690,v1::T749,b0::u31::T436,b0::c0::k25::T245,b0::c0::d0::u5::T100,b0::c0::d0::e0::n11::T0,b0::c0::d0::e0::v20::T0,b0::d0::e0::g0::e1::T77,c0::d0::v5::T164,y3::T540]) .nil .nil) (.node (960,[x4::T706,b0::h3::T436,b0::c0::d0::e0::e28::T0,b0::y24::T572,b0::d5::T572,b0::T455]) .nil .nil)) (.node (963,[j0::x0::T430,j0::c0::T601,[v1,d0,e0,g0,f0,w0,w1],b0::t0::T494,b0::c0::b1::T261,b0::c0::y24::T245,b0::c0::d1::d0::e0::T29,b0::c0::d5::T245,b0::c0::d0::k10::T85,[b0,c0,d0,e0,g0,k6,c1],b0::q4::T639,b0::d1::T572,b0::d0::T608,b0::d0::q5::T420,b0::d0::e0::v11::T189,b0::d0::e0::h7::T238,[c0,d0,e0,g0,q0,z26,f0],c0::d21::T245]) (.node (962,[p0::T792,b0::c0::d0::u29::T195,[b0,c0,d0,e0,g0,f0,i14]]) .nil .nil) (.node (964,[j0::c0::T626,[b0,c0,d0,e0,g0,f0,z17],v14::T745,[c0,d0,e0,a1,g0,k34,f0],b0::d0::l24::T85,c0::d0::m0::T149]) .nil .nil))) (.node (969,[h0::T742,j0::d0::T609,x0::b0::T456,b0::v0::T449,b0::r0::T487,b0::t0::T472,b0::z0::d0::T404,[b0,c0,d0,e0,g0,l35,f0],[b0,c0,d0,e0,g0,q12,f0],b0::c0::d0::f5::T151,b0::b1::T591,b0::q4::T580,b0::d1::d0::e0::T225,t3::T739,m4::T572]) (.node (967,[b0::g4::T495,b0::z0::T485,b0::d0::e0::g0::e1::T81,b0::e0::g0::e1::T233]) (.node (966,[p3::T713,j2::T746,n1::c0::T532,x4::T689,a20::c0::d0::T341,v1::c0::T574,b0::b5::T450,b0::v0::d0::s0::T100,b0::r0::c0::d5::T85,b0::o29::T436,b0::o5::c0::d0::T156,[b0,c0,j6,d0,e0,g0,o3],b0::c0::q4::T361,b0::T744,b0::c0::d7::d0::e0::T32,b0::T747,b0::c0::d0::q5::T193,b0::c0::d0::e0::v11::T0,b0::c0::d0::e0::h7::T64,b0::T779,b0::d0::e0::c4::T164,s2::c0::T506,s2::T749]) .nil .nil) (.node (968,[n1::T758,b0::z0::T592,[b0,c0,d0,e0,g0,u15,f0],b0::c0::f1::T330,j0::T542,b0::c0::e0::T148,[b0,d0,e0,g0,f0,g32],m3::T556]) .nil .nil)) (.node (971,[j0::c0::d0::T304,c20::T661,c0::d0::f6::T388,b0::e23::T245,T797]) (.node (970,[b0::c0::e0::g0::e1::T55]) .nil .nil) (.node (972,[j0::x0::T448,j0::T748,b0::r0::T530,b0::r0::T572,b0::z0::T474,b0::c0::b1::T262,b0::c0::d1::T272,b0::d0::e0::m0::T161,c0::d0::e0::r5::T141,c0::d0::e0::g0::q0::T70,b0::r3::T259,c0::d1::T265,T745]) .nil .nil))))
def S6_61 : CT := (.node (981,[w20::T661,v1::d0::T635,b0::c0::d1::T258,b0::c0::d0::s0::T98,b0::c0::d0::e0::h7::T77,b0::c0::T590,b0::d0::e0::T396,[b0,d0,e0,g0,w0,c1,o3],T710]) (.node (977,[v1::q4::T572,b0::v0::T475,b0::d10::T436,[b0,d0,e0,g0,f0,f17,w0]]) (.node (975,[b4::T688,l1::c0::m1::T245,p3::b0::c0::d0::e0::T26,h0::r0::T518,j0::e24::T436,j0::r0::T491,h2::c0::d0::e0::l7::T0,b0::l3::T440,b0::h3::c0::d0::n5::T0,b0::h3::T543,b0::T728,b0::d0::y5::e0::q23::T0,d0::e0::j1::w2::T189,r0::T434]) (.node (974,[b2::T752,j0::h1::T458,j0::t0::T543,j0::j3::T436,j0::z0::T493,j0::c0::d0::f1::e0::T7,b0::a23::T546,b0::c0::t28::T245,[b0,c0,d0,e0,g0,f0,s31],[b0,c0,d0,j1,f0,x5,k1],b0::c0::d0::g0::t6::T42,c0::d0::e0::a28::T0,m3::T540]) .nil .nil) (.node (976,[j0::c0::d0::h5::T157,l19::T729,u19::T780,b0::c0::d0::k0::k30::T0,b0::c0::k0::T341]) .nil .nil)) (.node (979,[b0::c0::d0::g0::g1::T83,b0::d0::o1::T353,c0::d0::m0::a1::T184]) (.node (978,[b0::f21::T436,b0::r3::T585,b0::c0::d0::e0::k30::T0,b0::y3::T581,c0::d0::e0::m0::g0::T70,c0::d0::e0::j1::T160,c0::d0::w2::T183]) .nil .nil) (.node (980,[j0::T658,n1::l0::T436,h30::T661,v1::c0::T520,[b0,c0,d0,e0,g0,f0,f17],c0::d0::e0::T407,b0::d0::e0::p6::T10,[c0,d0,e0,g0,q0,q6]]) .nil .nil))) (.node (985,[x0::y1::T559,v6::T767,[b0,c0,d0,e0,g0,t35,f0],[b0,c0,d0,e0,g0,f0,u36]]) (.node (983,[j0::T657,v6::T708,q20::r0::T440,b0::c0::d0::s0::o30::T0,[b0,c0,d0,e0,g0,f0,h12],c0::m4::T526,c0::d0::T630,d0::e0::f6::m0::T140]) (.node (982,[x3::T767,h0::T706,b0::c0::k23::T245,b0::c0::T532,b0::d0::e0::g0::t35::T46]) .nil .nil) (.node (984,[[x0,b0,c0,d0,e0,y0,m6],f7::b0::c0::d0::e0::T60,r1::T760,v1::T770,b0::r0::s0::T327,b0::o4::c0::T335,b0::d4::T449,b0::c0::g27::T245,[b0,c0,d0,l6,e0,g0,w3],b0::T758,b0::c0::d0::v5::T201,e12::T756,[c0,d0,s0,e0,g0,y33,f0],c0::d0::e0::b12::T195,c0::d0::e0::w2::g9::T0,[c0,d0,e0,g0,w6,f0,c10]]) .nil .nil)) (.node (987,[e21::T661,x0::b0::d0::r5::T189,b0::c0::d0::e0::j24::T0,i4::T763]) (.node (986,[j0::c0::d0::k5::T85,h1::s2::T476,z6::T767,c0::d0::e0::m0::T11,d0::T634]) .nil .nil) (.node (988,[x3::T756,h0::T689,[j0,c0,e0,g0,f0,c6,c1],l19::c0::d0::T304,x4::T673,b0::r0::T532,c0::d0::e0::g0::q0::T60,d1::d0::q3::T340]) .nil .nil))))
def R6_126 : CT := .node (973,[l1::T681,n0::T714,b0::c0::q8::T245,b0::c0::d0::f1::T129]) S6_60 S6_61
def S6_62 : CT := (.node (998,[h0::T712,j0::x0::T486,j0::T686,b0::r0::z3::T245,b0::c0::d0::m0::T175,b0::f3::d0::t13::T85,c0::d0::e0::g0::o34::T51]) (.node (993,[j0::h1::T506,j0::T700,p0::c0::d0::l5::T164,z6::b0::T476,l0::T717,b0::r0::T452]) (.node (991,[j0::T724,n1::c0::d7::T245,p0::b0::f3::T284,v6::T756,v1::z0::T572,y1::T770,c0::d0::q3::T340]) (.node (990,[h0::b0::T574,j0::T725,j0::c0::d0::e0::T118,p15::T661,x0::T688,h2::c0::d0::e0::i28::T0,b0::r0::T448,b0::r0::T543,b0::c0::T536]) .nil .nil) (.node (992,[z6::T756,x0::b0::c0::d0::e0::T25,n0::T750,v1::c0::T591,b0::t0::T471,b0::n22::T436,b0::z3::T436,[b0,c0,d0,e0,g0,g6,i14],s2::T770,T702,d0::T622]) .nil .nil)) (.node (996,[b2::b0::T489,r2::T648,[r2,b0,c0,d0,e0,y6,f0],p1::b0::T516,j0::l0::T491,x0::b0::r0::T289,[n2,b0,c0,d0,e0,g0,e6],l0::T661,b0::c0::d1::T255,b0::c0::d0::s0::T95,[b0,c0,d0,e0,g0,g6,w0],b0::d0::q5::T371,i22::T785,c0::j7::j21::T245]) (.node (994,[j0::c0::T516,v1::T733,b0::p30::T436,b0::c0::b1::T271,[b0,c0,d0,e0,g0,f0,l18],b0::c0::e0::u4::T171,b0::m3::T581,c0::d0::e0::m0::T204,d1::T795,c0::d0::e0::T150]) .nil .nil) (.node (997,[b0::c0::e18::T245,b0::d0::q5::T404,i4::T785,c0::s4::T556,c0::T795,c0::d0::m0::T402]) .nil .nil))) (.node (1002,[[b0,c0,d0,f1,e0,g0,a6],b0::c0::d0::i33::T149,s2::T733,t0::T793,c0::d0::q25::T324]) (.node (1000,[j0::c0::d0::e0::l36::T0,l2::w5::T436,x0::T793,n0::T778,b0::c0::d0::q5::T151]) (.node (999,[j0::c0::j7::T245,n1::T727,p0::T790,b0::c0::d0::e0::u0::T8,[b0,c0,d0,e0,g0,q36,f0],b0::c0::d0::l5::T171,c0::d0::m0::T143]) .nil .nil) (.node (1001,[b0::d0::u5::T353,y1::T733,c0::d0::e0::g0::w6::T61,d0::e0::x23::T164]) .nil .nil)) (.node (1004,[x2::b0::l22::T245,b0::z0::T492,[b0,c0,d0,f1,e0,g0,o6],b0::c0::d0::u5::T85,b0::c0::d0::e0::m15::T0,b0::c0::r4::k10::T85,b0::d7::T572,b0::d0::e0::r5::T189]) (.node (1003,[l2::T660,b0::c0::d0::e0::w35::T0,[b0,c0,d0,e0,g0,k32,f0],b0::c0::d0::e0::o0::T83,c0::s4::T540,[c0,d0,e0,g0,q0,f0,q32]]) .nil .nil) (.node (1005,[f2::T650,j0::c0::T527,x0::b0::c0::d0::r5::T8,b0::r0::T445,b0::c0::d0::k0::T137,s21::T756,b0::c0::e0::T152,T751]) .nil .nil))))
def S6_63 : CT := (.node (1014,[b0::c0::d0::e0::u0::T4,[b0,d0,e0,g0,w0,k1,z5],c0::f19::T583,d0::e0::T647,T649]) (.node (1010,[h0::T673,j0::c0::e0::j1::T166,x0::b0::c0::r4::T110,b0::r3::T487,b0::d0::r4::T353]) (.node (1008,[j2::T684,[b0,c0,d0,e0,g0,u16,f0],c0::d0::e0::b7::T160,d0::e0::g0::q0::T236]) (.node (1007,[j0::m9::T436,x0::T713,f7::b0::T458,b0::z3::T543,b0::c0::d1::T309,b0::c0::d7::T245,b0::c0::d7::s0::T112,b0::c0::d0::e0::T137,b0::c0::r4::T310,b0::c0::r4::T353]) .nil .nil) (.node (1009,[n0::d0::e0::g0::T228,b0::t0::T528,b0::z0::T467,b0::c0::d0::e0::g35::T0,[b0,c0,d0,e0,g0,r27,f0],[b0,c0,d0,e0,g0,e1,g32],b0::c0::e0::g0::p27::T46,b0::f3::T583,b0::b1::T638,b0::d0::f1::T418,b0::d0::e0::j1::T235]) .nil .nil)) (.node (1012,[j20::T661,n0::T776,b0::v0::T572,b0::c0::i0::T295,b0::c0::b1::T358,b0::c0::d0::f1::T184,b0::c0::d0::e0::j1::T57,[b0,c0,d0,e0,g0,l27,f0],b0::d0::e0::g0::p27::T46,b0::d0::e0::g0::w0::T82,c0::d0::e0::s1::T164,[b0,c0,d0,f0,x5,k1],[b0,c0,d0,f0,g1,m7]]) (.node (1011,[l0::T672,b0::c0::l4::T358,t4::T767,c0::d0::e0::T413,j0::T597]) .nil .nil) (.node (1013,[f2::l1::T436,x0::b0::s4::T245,b0::r0::d7::T245,b0::r0::d0::e0::T137,b0::r3::T524,b0::r3::T530,b0::r3::T572,b0::c0::d7::T272,b0::c0::T529,b0::c0::d0::h5::T139,q20::T436,v1::T592,b0::y3::T305,d0::e0::w2::T189]) .nil .nil))) (.node (1018,[j0::c0::e0::T405,n1::T735,b0::c0::d0::b25::T85,[b0,c0,d0,g0,f0,o0,x5],b0::d0::q3::e0::k16::T0,c0::n28::T556,c0::d0::e0::m0::T142]) (.node (1016,[a0::T765,h0::T718,x0::b0::c0::d0::e0::T26,b0::r0::T486,b0::r3::T436,T765]) (.node (1015,[[b4,b0,c0,d0,e0,g7,f0],t1::T737,j0::c0::T589,d36::T661,b0::l3::T479,b0::t3::c0::d0::p5::T0,b0::v0::T431,b0::T727,[b0,c0,d0,e0,g0,p27,f0],b0::c0::d0::T373,b0::d0::e0::u3::T151,c0::d0::k0::T392,[c0,d0,e0,g0,q0,f0,d33],d0::e0::m0::s1::T189,c0::d0::T377]) .nil .nil) (.node (1017,[[b0,c0,d0,e0,g0,b35,f0],b0::c0::e0::a1::T168,t4::T756,c0::d0::e0::T392]) .nil .nil)) (.node (1020,[j0::n0::T517,q20::c0::T566]) (.node (1019,[h1::T721,n0::T706,v1::d0::q5::T353,b0::r0::T529,b0::y17::T436,b0::r3::d1::T272,b0::c0::d0::s1::T203,c0::k2::T546,h2::T591,u18::T572,i4::T433,i4::T487]) .nil .nil) .nil)))
def R6_127 : CT := .node (1006,[b0::c0::d5::T373,b0::c0::d0::e0::p34::T0,[b0,c0,d0,e0,g0,q6,k1],b0::d0::e0::g35::T189,r0::c0::d0::e0::q0::T26,[c0,d0,e0,g0,w6,r9,f0]]) S6_62 S6_63
def R6_128 : CT := .node (989,[j0::c0::d0::e0::n5::T0,l2::T791,z6::T798,b0::z3::T572,b0::c0::d0::r24::T85,[b0,c0,d0,e0,g0,w34,f0],c0::d0::f1::T123]) R6_126 R6_127
def R6_129 : CT := .node (957,[j0::T654,j0::T719,p0::c0::l4::T324,l2::c0::k0::T344,g3::t0::T556,s20::T661,b0::h3::T572,b0::c0::q22::T245,[b0,c0,d0,e0,g0,f0,d24],[b0,c0,d0,e0,f0,c1,m7],b0::c0::l4::T344,p9::T436]) R6_125 R6_128
def R6_130 : CT := .node (893,[h1::T695,b0::v0::T450,b0::c0::d0::h29::T169,b0::c0::y4::T97,c0::d0::h5::T157]) R6_122 R6_129
def R6_131 : CT := .node (764,[p0::b0::c0::l4::T129,b0::t0::T576,b0::z0::c0::T271,b0::c0::r4::T336]) R6_115 R6_130
def R6_132 : CT := .node (508,[j0::T688,j0::c0::d0::f1::T113,b0::c0::c35::T245]) R6_100 R6_131
def S8_0 : CT := (.node (305,[x0::T661]) (.node (87,[T756]) (.node (64,[b0::T743]) (.node (35,[b0::T776]) (.node (29,[b0::T742]) .nil .nil) .nil) (.node (81,[T767]) .nil .nil)) (.node (111,[h0::T661]) (.node (107,[b0::T783]) .nil .nil) (.node (148,[n0::T661]) .nil .nil))) (.node (439,[b0::T761]) (.node (320,[b0::T748]) (.node (307,[b0::T729]) .nil .nil) (.node (392,[T648]) .nil .nil)) (.node (491,[h1::T661]) (.node (482,[b0::T768]) .nil .nil) (.node (498,[p0::T661]) .nil .nil))))
def S8_1 : CT := (.node (845,[b0::T770]) (.node (723,[b0::T763]) (.node (539,[b0::T756]) (.node (533,[b0::T767]) .nil .nil) (.node (670,[b0::T784]) .nil .nil)) (.node (819,[b0::T749]) (.node (758,[T717]) .nil .nil) (.node (844,[j0::T661]) .nil .nil))) (.node (975,[b0::T728]) (.node (899,[b0::T780]) (.node (855,[b0::T733]) .nil .nil) (.node (966,[b0::T744,b0::T747,b0::T779]) .nil .nil)) (.node (996,[l0::T661]) (.node (984,[b0::T758]) .nil .nil) (.node (1015,[b0::T727]) .nil .nil))))
def R8_133 : CT := .node (515,[b0::T777]) S8_0 S8_1
def layer4 : CT := R4_6
def layer5 : CT := R5_69
def layer6 : CT := R6_132
def layer8 : CT := R8_133
def layers (k : Nat) : CT := if k=4 then layer4 else if k=5 then layer5 else if k=6 then layer6 else if k=8 then layer8 else .nil
def table (k : Nat) (b : Fin 1021) : List (List W) := PEqualNP.Outside.V_meta_112302__k12_aux.Tree.lookup b.val (layers k)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_0 : checkRows (validNode table 4) S4_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_1 : checkRows (validNode table 4) S4_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_2 : checkRows (validNode table 4) S4_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_3 : checkRows (validNode table 4) S4_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_4 : checkRows (validNode table 4) S4_4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_5 : checkRows (validNode table 4) S4_5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_6 : checkRows (validNode table 4) S4_6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS4_7 : checkRows (validNode table 4) S4_7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_0 : checkRows (validNode table 5) S5_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_1 : checkRows (validNode table 5) S5_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_2 : checkRows (validNode table 5) S5_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_3 : checkRows (validNode table 5) S5_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_4 : checkRows (validNode table 5) S5_4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_5 : checkRows (validNode table 5) S5_5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_6 : checkRows (validNode table 5) S5_6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_7 : checkRows (validNode table 5) S5_7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_8 : checkRows (validNode table 5) S5_8 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_9 : checkRows (validNode table 5) S5_9 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_10 : checkRows (validNode table 5) S5_10 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_11 : checkRows (validNode table 5) S5_11 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_12 : checkRows (validNode table 5) S5_12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_13 : checkRows (validNode table 5) S5_13 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_14 : checkRows (validNode table 5) S5_14 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_15 : checkRows (validNode table 5) S5_15 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_16 : checkRows (validNode table 5) S5_16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_17 : checkRows (validNode table 5) S5_17 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_18 : checkRows (validNode table 5) S5_18 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_19 : checkRows (validNode table 5) S5_19 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_20 : checkRows (validNode table 5) S5_20 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_21 : checkRows (validNode table 5) S5_21 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_22 : checkRows (validNode table 5) S5_22 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_23 : checkRows (validNode table 5) S5_23 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_24 : checkRows (validNode table 5) S5_24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_25 : checkRows (validNode table 5) S5_25 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_26 : checkRows (validNode table 5) S5_26 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_27 : checkRows (validNode table 5) S5_27 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_28 : checkRows (validNode table 5) S5_28 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_29 : checkRows (validNode table 5) S5_29 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_30 : checkRows (validNode table 5) S5_30 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_31 : checkRows (validNode table 5) S5_31 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_32 : checkRows (validNode table 5) S5_32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_33 : checkRows (validNode table 5) S5_33 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_34 : checkRows (validNode table 5) S5_34 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_35 : checkRows (validNode table 5) S5_35 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_36 : checkRows (validNode table 5) S5_36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_37 : checkRows (validNode table 5) S5_37 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_38 : checkRows (validNode table 5) S5_38 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_39 : checkRows (validNode table 5) S5_39 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_40 : checkRows (validNode table 5) S5_40 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_41 : checkRows (validNode table 5) S5_41 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_42 : checkRows (validNode table 5) S5_42 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_43 : checkRows (validNode table 5) S5_43 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_44 : checkRows (validNode table 5) S5_44 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_45 : checkRows (validNode table 5) S5_45 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_46 : checkRows (validNode table 5) S5_46 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_47 : checkRows (validNode table 5) S5_47 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_48 : checkRows (validNode table 5) S5_48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_49 : checkRows (validNode table 5) S5_49 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_50 : checkRows (validNode table 5) S5_50 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_51 : checkRows (validNode table 5) S5_51 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_52 : checkRows (validNode table 5) S5_52 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_53 : checkRows (validNode table 5) S5_53 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_54 : checkRows (validNode table 5) S5_54 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_55 : checkRows (validNode table 5) S5_55 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_56 : checkRows (validNode table 5) S5_56 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_57 : checkRows (validNode table 5) S5_57 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_58 : checkRows (validNode table 5) S5_58 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_59 : checkRows (validNode table 5) S5_59 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_60 : checkRows (validNode table 5) S5_60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_61 : checkRows (validNode table 5) S5_61 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_62 : checkRows (validNode table 5) S5_62 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS5_63 : checkRows (validNode table 5) S5_63 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_0 : checkRows (validNode table 6) S6_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_1 : checkRows (validNode table 6) S6_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_2 : checkRows (validNode table 6) S6_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_3 : checkRows (validNode table 6) S6_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_4 : checkRows (validNode table 6) S6_4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_5 : checkRows (validNode table 6) S6_5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_6 : checkRows (validNode table 6) S6_6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_7 : checkRows (validNode table 6) S6_7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_8 : checkRows (validNode table 6) S6_8 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_9 : checkRows (validNode table 6) S6_9 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_10 : checkRows (validNode table 6) S6_10 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_11 : checkRows (validNode table 6) S6_11 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_12 : checkRows (validNode table 6) S6_12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_13 : checkRows (validNode table 6) S6_13 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_14 : checkRows (validNode table 6) S6_14 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_15 : checkRows (validNode table 6) S6_15 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_16 : checkRows (validNode table 6) S6_16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_17 : checkRows (validNode table 6) S6_17 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_18 : checkRows (validNode table 6) S6_18 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_19 : checkRows (validNode table 6) S6_19 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_20 : checkRows (validNode table 6) S6_20 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_21 : checkRows (validNode table 6) S6_21 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_22 : checkRows (validNode table 6) S6_22 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_23 : checkRows (validNode table 6) S6_23 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_24 : checkRows (validNode table 6) S6_24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_25 : checkRows (validNode table 6) S6_25 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_26 : checkRows (validNode table 6) S6_26 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_27 : checkRows (validNode table 6) S6_27 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_28 : checkRows (validNode table 6) S6_28 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_29 : checkRows (validNode table 6) S6_29 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_30 : checkRows (validNode table 6) S6_30 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_31 : checkRows (validNode table 6) S6_31 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_32 : checkRows (validNode table 6) S6_32 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_33 : checkRows (validNode table 6) S6_33 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_34 : checkRows (validNode table 6) S6_34 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_35 : checkRows (validNode table 6) S6_35 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_36 : checkRows (validNode table 6) S6_36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_37 : checkRows (validNode table 6) S6_37 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_38 : checkRows (validNode table 6) S6_38 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_39 : checkRows (validNode table 6) S6_39 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_40 : checkRows (validNode table 6) S6_40 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_41 : checkRows (validNode table 6) S6_41 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_42 : checkRows (validNode table 6) S6_42 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_43 : checkRows (validNode table 6) S6_43 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_44 : checkRows (validNode table 6) S6_44 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_45 : checkRows (validNode table 6) S6_45 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_46 : checkRows (validNode table 6) S6_46 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_47 : checkRows (validNode table 6) S6_47 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_48 : checkRows (validNode table 6) S6_48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_49 : checkRows (validNode table 6) S6_49 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_50 : checkRows (validNode table 6) S6_50 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_51 : checkRows (validNode table 6) S6_51 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_52 : checkRows (validNode table 6) S6_52 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_53 : checkRows (validNode table 6) S6_53 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_54 : checkRows (validNode table 6) S6_54 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_55 : checkRows (validNode table 6) S6_55 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_56 : checkRows (validNode table 6) S6_56 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_57 : checkRows (validNode table 6) S6_57 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_58 : checkRows (validNode table 6) S6_58 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_59 : checkRows (validNode table 6) S6_59 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_60 : checkRows (validNode table 6) S6_60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_61 : checkRows (validNode table 6) S6_61 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_62 : checkRows (validNode table 6) S6_62 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cS6_63 : checkRows (validNode table 6) S6_63 = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid4 : checkRows (validNode table 4) layer4 = true := by
  exact (checkRows_node (validNode table 4) 581 [d0::m0::T234] R4_2 R4_5 (checkRows_node (validNode table 4) 291 [[b0,e0,g0,w0,f27]] R4_0 R4_1 (checkRows_node (validNode table 4) 151 [h1::T387] S4_0 S4_1 cS4_0 (by decide +kernel) cS4_1) (by decide +kernel) (checkRows_node (validNode table 4) 398 [c0::k25::T150] S4_2 S4_3 cS4_2 (by decide +kernel) cS4_3)) (by decide +kernel) (checkRows_node (validNode table 4) 782 [b0::T288] R4_3 R4_4 (checkRows_node (validNode table 4) 681 [c0::a33::h5::T12] S4_4 S4_5 cS4_4 (by decide +kernel) cS4_5) (by decide +kernel) (checkRows_node (validNode table 4) 912 [d0::e0::T134] S4_6 S4_7 cS4_6 (by decide +kernel) cS4_7)))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid5 : checkRows (validNode table 5) layer5 = true := by
  exact (checkRows_node (validNode table 5) 511 [[b0,c0,d0,e0,g0,t31]] R5_37 R5_68 (checkRows_node (validNode table 5) 261 [x0::b0::T259] R5_21 R5_36 (checkRows_node (validNode table 5) 127 [[d0,e0,m0,g0,e1,g32]] R5_13 R5_20 (checkRows_node (validNode table 5) 65 [T427,c0::d0::f1::T154,c0::d0::m28::T209] R5_9 R5_12 (checkRows_node (validNode table 5) 36 [T662] R5_7 R5_8 (checkRows_node (validNode table 5) 20 [m21::T470] S5_0 S5_1 cS5_0 (by decide +kernel) cS5_1) (by decide +kernel) (checkRows_node (validNode table 5) 51 [[d0,f1,m0,g0,y0,w0],r0::T496,m4::d0::T401] S5_2 S5_3 cS5_2 (by decide +kernel) cS5_3)) (by decide +kernel) (checkRows_node (validNode table 5) 89 [T705,T670] R5_10 R5_11 (checkRows_node (validNode table 5) 78 [T801] S5_4 S5_5 cS5_4 (by decide +kernel) cS5_5) (by decide +kernel) (checkRows_node (validNode table 5) 115 [c0::d1::T282,c0::T597,c0::d0::T312,T683,T738] S5_6 S5_7 cS5_6 (by decide +kernel) cS5_7))) (by decide +kernel) (checkRows_node (validNode table 5) 193 [c0::d0::h5::T187,d0::T618] R5_16 R5_19 (checkRows_node (validNode table 5) 158 [j0::d0::e0::T176] R5_14 R5_15 (checkRows_node (validNode table 5) 142 [T695,d2::T572,j0::c0::d1::T89] S5_8 S5_9 cS5_8 (by decide +kernel) cS5_9) (by decide +kernel) (checkRows_node (validNode table 5) 179 [i4::c0::l34::T85] S5_10 S5_11 cS5_10 (by decide +kernel) cS5_11)) (by decide +kernel) (checkRows_node (validNode table 5) 231 [b1::T597] R5_17 R5_18 (checkRows_node (validNode table 5) 205 [c0::d0::h5::T181,d0::e0::o2::T147] S5_12 S5_13 cS5_12 (by decide +kernel) cS5_13) (by decide +kernel) (checkRows_node (validNode table 5) 244 [[d0,e0,w0,m7,y14]] S5_14 S5_15 cS5_14 (by decide +kernel) cS5_15)))) (by decide +kernel) (checkRows_node (validNode table 5) 393 [p0::T429] R5_28 R5_35 (checkRows_node (validNode table 5) 320 [T746] R5_24 R5_27 (checkRows_node (validNode table 5) 289 [b0::T496] R5_22 R5_23 (checkRows_node (validNode table 5) 276 [j0::T591] S5_16 S5_17 cS5_16 (by decide +kernel) cS5_17) (by decide +kernel) (checkRows_node (validNode table 5) 308 [j0::u5::T370,l2::T534] S5_18 S5_19 cS5_18 (by decide +kernel) cS5_19)) (by decide +kernel) (checkRows_node (validNode table 5) 354 [j0::T475,T764] R5_25 R5_26 (checkRows_node (validNode table 5) 339 [[c0,d0,e0,f0,m7,u2],c0::n29::T195] S5_20 S5_21 cS5_20 (by decide +kernel) cS5_21) (by decide +kernel) (checkRows_node (validNode table 5) 376 [d0::T614] S5_22 S5_23 cS5_22 (by decide +kernel) cS5_23))) (by decide +kernel) (checkRows_node (validNode table 5) 445 [c0::d0::T399,b0::d0::d30::T100] R5_31 R5_34 (checkRows_node (validNode table 5) 419 [c0::T613,o21::T572] R5_29 R5_30 (checkRows_node (validNode table 5) 406 [c3::T536] S5_24 S5_25 cS5_24 (by decide +kernel) cS5_25) (by decide +kernel) (checkRows_node (validNode table 5) 433 [j0::T486,j0::x0::s4::T85,j0::r0::d7::T85,j0::r3::T242] S5_26 S5_27 cS5_26 (by decide +kernel) cS5_27)) (by decide +kernel) (checkRows_node (validNode table 5) 481 [x0::r0::T282,q18::T436] R5_32 R5_33 (checkRows_node (validNode table 5) 466 [T739,d0::f1::m0::T214] S5_28 S5_29 cS5_28 (by decide +kernel) cS5_29) (by decide +kernel) (checkRows_node (validNode table 5) 494 [T707] S5_30 S5_31 cS5_30 (by decide +kernel) cS5_31))))) (by decide +kernel) (checkRows_node (validNode table 5) 767 [d2::T465,j0::T464,T731,[c0,d0,f1,m0,g0,a6]] R5_52 R5_67 (checkRows_node (validNode table 5) 643 [b0::d0::e0::T214] R5_44 R5_51 (checkRows_node (validNode table 5) 589 [c0::T547] R5_40 R5_43 (checkRows_node (validNode table 5) 551 [l2::T432] R5_38 R5_39 (checkRows_node (validNode table 5) 538 [c0::T536,c0::T288] S5_32 S5_33 cS5_32 (by decide +kernel) cS5_33) (by decide +kernel) (checkRows_node (validNode table 5) 575 [c0::d0::h5::T193] S5_34 S5_35 cS5_34 (by decide +kernel) cS5_35)) (by decide +kernel) (checkRows_node (validNode table 5) 618 [[b0,c0,d0,e0,g0,x32],b0::e0::u4::j1::T10] R5_41 R5_42 (checkRows_node (validNode table 5) 605 [d0::e0::h5::T215,d0::f1::t9::T100] S5_36 S5_37 cS5_36 (by decide +kernel) cS5_37) (by decide +kernel) (checkRows_node (validNode table 5) 632 [d0::T387,j0::t0::T370] S5_38 S5_39 cS5_38 (by decide +kernel) cS5_39))) (by decide +kernel) (checkRows_node (validNode table 5) 706 [d0::h5::T390] R5_47 R5_50 (checkRows_node (validNode table 5) 672 [T642] R5_45 R5_46 (checkRows_node (validNode table 5) 658 [h1::T597] S5_40 S5_41 cS5_40 (by decide +kernel) cS5_41) (by decide +kernel) (checkRows_node (validNode table 5) 690 [d0::T611,d0::e0::m0::T190] S5_42 S5_43 cS5_42 (by decide +kernel) cS5_43)) (by decide +kernel) (checkRows_node (validNode table 5) 734 [j0::e0::g0::c6::T74] R5_48 R5_49 (checkRows_node (validNode table 5) 721 [d0::m0::f0::T241] S5_44 S5_45 cS5_44 (by decide +kernel) cS5_45) (by decide +kernel) (checkRows_node (validNode table 5) 751 [d0::a33::T124,f2::T427] S5_46 S5_47 cS5_46 (by decide +kernel) cS5_47)))) (by decide +kernel) (checkRows_node (validNode table 5) 893 [c0::d0::h5::T157,[c0,d0,g0,f0,v30]] R5_59 R5_66 (checkRows_node (validNode table 5) 829 [i4::T534] R5_55 R5_58 (checkRows_node (validNode table 5) 801 [[b0,d0,e0,g0,e1,g32],c0::d0::t9::T85,c0::d0::g0::t6::T43] R5_53 R5_54 (checkRows_node (validNode table 5) 782 [b0::T536,b0::T288,b0::r0::T258] S5_48 S5_49 cS5_48 (by decide +kernel) cS5_49) (by decide +kernel) (checkRows_node (validNode table 5) 815 [d0::T380,z6::T465] S5_50 S5_51 cS5_50 (by decide +kernel) cS5_51)) (by decide +kernel) (checkRows_node (validNode table 5) 864 [b0::c0::T331,c0::T541,j0::T622] R5_56 R5_57 (checkRows_node (validNode table 5) 845 [T766,c0::m4::T344,r0::s0::T339] S5_52 S5_53 cS5_52 (by decide +kernel) cS5_53) (by decide +kernel) (checkRows_node (validNode table 5) 880 [c0::d0::m28::T207,c0::d1::T386,c0::T642] S5_54 S5_55 cS5_54 (by decide +kernel) cS5_55))) (by decide +kernel) (checkRows_node (validNode table 5) 957 [p9::T436] R5_62 R5_65 (checkRows_node (validNode table 5) 923 [f3::T535] R5_60 R5_61 (checkRows_node (validNode table 5) 906 [d0::f1::e0::T165,d0::e0::q0::T76] S5_56 S5_57 cS5_56 (by decide +kernel) cS5_57) (by decide +kernel) (checkRows_node (validNode table 5) 941 [j0::T496,[j0,d0,e0,g0,y0,m6]] S5_58 S5_59 cS5_58 (by decide +kernel) cS5_59)) (by decide +kernel) (checkRows_node (validNode table 5) 986 [d0::f1::T378,c0::d0::e0::m0::T11,d0::T634] R5_63 R5_64 (checkRows_node (validNode table 5) 971 [b0::e23::T245,T797] S5_60 S5_61 cS5_60 (by decide +kernel) cS5_61) (by decide +kernel) (checkRows_node (validNode table 5) 1003 [T618] S5_62 S5_63 cS5_62 (by decide +kernel) cS5_63))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid6 : checkRows (validNode table 6) layer6 = true := by
  exact (checkRows_node (validNode table 6) 508 [j0::T688,j0::c0::d0::f1::T113,b0::c0::c35::T245] R6_100 R6_131 (checkRows_node (validNode table 6) 254 [p0::T664,g3::T717,b0::T800,s2::T783,c0::e0::m0::e2::T171] R6_84 R6_99 (checkRows_node (validNode table 6) 127 [b0::c0::d0::j5::T151,b0::c0::d0::m0::T207,b0::i0::T586,c0::c2::T570,c0::d6::T556] R6_76 R6_83 (checkRows_node (validNode table 6) 64 [f2::c0::T523,h0::n0::T572,b0::b5::c0::d0::e0::T29,b0::b5::T572,b0::l3::T522,b0::r0::b1::T310,b0::t4::c0::d0::T145,b0::c0::b1::d0::f1::T7,b0::T743,b0::c0::d0::t5::T203,[b0,d0,e0,g0,f0,w0,o9],c0::d0::e0::m0::T158] R6_72 R6_75 (checkRows_node (validNode table 6) 32 [n0::T718,[b0,c0,d0,e0,g0,e34,f0],b0::c0::d0::l5::T195,b0::d0::e0::g0::T228] R6_70 R6_71 (checkRows_node (validNode table 6) 15 [n2::T715,b0::r0::d4::T245,b0::T750,z35::T465,b0::T470] S6_0 S6_1 cS6_0 (by decide +kernel) cS6_1) (by decide +kernel) (checkRows_node (validNode table 6) 48 [n1::T743,i25::T724,l2::T654,c0::d0::T379] S6_2 S6_3 cS6_2 (by decide +kernel) cS6_3)) (by decide +kernel) (checkRows_node (validNode table 6) 96 [[c0,d0,e0,g0,q0,m6],d0::e0::o2::T189] R6_73 R6_74 (checkRows_node (validNode table 6) 80 [p0::b0::T573,b0::c0::b1::T278,c3::T734] S6_4 S6_5 cS6_4 (by decide +kernel) cS6_5) (by decide +kernel) (checkRows_node (validNode table 6) 112 [[b0,c0,d0,e0,g0,f0,l31],b0::c0::e0::u0::T146,b0::T628] S6_6 S6_7 cS6_6 (by decide +kernel) cS6_7))) (by decide +kernel) (checkRows_node (validNode table 6) 191 [b0::t0::T591,c0::d0::e0::s1::T206,c0::d0::e0::g0::w6::T57,b0::f3::T307] R6_79 R6_82 (checkRows_node (validNode table 6) 159 [x1::T661,j0::p0::T445,j0::c0::e0::l7::T195,h1::c0::d0::T413,y18::T768,x0::d0::T631,n2::T676,q18::T761,b0::r3::c0::T259,[b0,d0,e0,g0,w0,k1,e4],c0::d1::T632,[c0,d0,e0,j1,g0,q0,k1],c0::s0::T632,T694] R6_77 R6_78 (checkRows_node (validNode table 6) 143 [h0::T773,j0::d0::e0::T418,b0::v0::T492,b0::c0::e27::T257,c0::d0::k0::T320] S6_8 S6_9 cS6_8 (by decide +kernel) cS6_9) (by decide +kernel) (checkRows_node (validNode table 6) 175 [v2::T685,v2::T696,v6::c0::i0::T267,x2::T717,b0::c0::r32::T245,b0::c0::d0::l5::T180,b0::d0::e0::v5::T189,y1::T742,z0::T767] S6_10 S6_11 cS6_10 (by decide +kernel) cS6_11)) (by decide +kernel) (checkRows_node (validNode table 6) 223 [z10::T652,h0::T697,b0::c0::d0::e0::q0::T26,b0::d0::e0::a17::T189,c0::d0::e0::m0::T200] R6_80 R6_81 (checkRows_node (validNode table 6) 207 [j0::r0::T465,c0::j6::T540,c0::d0::m0::T413,r0::T498] S6_12 S6_13 cS6_12 (by decide +kernel) cS6_13) (by decide +kernel) (checkRows_node (validNode table 6) 239 [z10::T661,j0::c0::i5::T245,l0::T734,d2::T733,b0::c0::x15::T245] S6_14 S6_15 cS6_14 (by decide +kernel) cS6_15)))) (by decide +kernel) (checkRows_node (validNode table 6) 381 [c19::T777,b0::p7::T436,b0::c0::d0::e0::h7::T27,b0::c0::d0::e0::n6::T10,b0::c0::T553,b0::m3::T570,c0::d1::k2::T292,c0::d0::e0::m0::T155] R6_91 R6_98 (checkRows_node (validNode table 6) 318 [z3::T756,c0::m4::T581,n0::T465] R6_87 R6_90 (checkRows_node (validNode table 6) 286 [b0::z0::T434,b0::c0::d0::e0::m18::T0,[b0,c0,d0,e0,g0,f0,l17],[b0,d0,f1,e0,g0,y0,w0],h3::T756,c0::d1::T556,c0::d0::s0::T340,c0::T801] R6_85 R6_86 (checkRows_node (validNode table 6) 270 [x0::T759,b0::T723,b0::o14::T436,i4::c0::T619,a22::T767,c0::d0::e0::T374,n9::T436,j0::T450,c0::d0::h5::T185] S6_16 S6_17 cS6_16 (by decide +kernel) cS6_17) (by decide +kernel) (checkRows_node (validNode table 6) 302 [j0::T760,p0::T714,x0::T717,n0::T686,b0::c0::n15::T245,b0::f3::T543,b0::d0::e0::h6::x23::T0,c0::k23::T556,c0::d0::o1::T340,c0::d0::e0::i28::T195] S6_18 S6_19 cS6_18 (by decide +kernel) cS6_19)) (by decide +kernel) (checkRows_node (validNode table 6) 350 [n9::T651,n9::c0::T520,l20::T661,d2::T744,d2::T747,d2::T779,b0::c0::v27::T245,b0::c0::d0::k0::T95,b0::c0::d0::e0::a7::T59,b0::d0::y4::T353,d4::T767,c0::d0::f1::o2::T184,c0::d0::e0::f6::T181] R6_88 R6_89 (checkRows_node (validNode table 6) 334 [l0::T754,u18::d0::T639,b0::z3::T601,[b0,c0,d0,f1,e0,g0,e6],b0::c0::d0::k5::T85,b0::c0::d0::e0::l13::T0,b0::c0::d0::r5::T203,b0::d0::e0::n5::T189] S6_20 S6_21 cS6_20 (by decide +kernel) cS6_21) (by decide +kernel) (checkRows_node (validNode table 6) 366 [h0::T765,j0::d0::e0::h7::T189,b0::c0::e0::T405,b0::d0::e0::g0::y0::T74,g4::T756] S6_22 S6_23 cS6_22 (by decide +kernel) cS6_23))) (by decide +kernel) (checkRows_node (validNode table 6) 445 [j0::T684,d2::T789,b0::a23::T585,d0::e0::g0::q0::T235,c0::d0::T399] R6_94 R6_97 (checkRows_node (validNode table 6) 413 [j0::z0::T495,l2::T784,b0::c0::e27::T245,b0::c0::d0::k3::T203] R6_92 R6_93 (checkRows_node (validNode table 6) 397 [j0::b0::c0::e0::T196,b0::c0::d0::f25::T85,q11::T734,c0::d0::m0::j1::T203] S6_24 S6_25 cS6_24 (by decide +kernel) cS6_25) (by decide +kernel) (checkRows_node (validNode table 6) 429 [j0::T771] S6_26 S6_27 cS6_26 (by decide +kernel) cS6_27)) (by decide +kernel) (checkRows_node (validNode table 6) 477 [b0::y16::T436,b0::c0::d0::n7::T230,[b0,c0,d0,g0,f0,x5,g1],t0::T465] R6_95 R6_96 (checkRows_node (validNode table 6) 461 [r1::T656,b0::t0::T467,b0::c0::d0::e0::f6::T10] S6_28 S6_29 cS6_28 (by decide +kernel) cS6_29) (by decide +kernel) (checkRows_node (validNode table 6) 493 [j14::T745,a25::T725,b0::c0::d0::e0::b18::T0,t4::T750,c0::i0::T599,c0::d0::f1::T392,c0::d0::e0::g0::w6::T38] S6_30 S6_31 cS6_30 (by decide +kernel) cS6_31))))) (by decide +kernel) (checkRows_node (validNode table 6) 764 [p0::b0::c0::l4::T129,b0::t0::T576,b0::z0::c0::T271,b0::c0::r4::T336] R6_115 R6_130 (checkRows_node (validNode table 6) 636 [b0::c0::d0::l5::T169,b0::c0::d0::T400,b0::d0::e0::f6::T140,c0::m4::d0::e0::T150,c0::d0::e0::w2::T161,[b0,d0,e0,g0,w0,q6],T774] R6_107 R6_114 (checkRows_node (validNode table 6) 572 [j0::T796,h3::T741] R6_103 R6_106 (checkRows_node (validNode table 6) 540 [j2::T686,b0::c0::d0::e0::y0::T56,b0::d3::T531,b0::d0::e0::c4::T201,b0::d0::e0::g0::g7::T46,b0::d0::e0::g0::y0::T45,c0::k0::T620] R6_101 R6_102 (checkRows_node (validNode table 6) 524 [j0::h1::T483,j0::c0::d1::T358,j0::c0::s0::T358,j0::c0::T638,d2::b0::T495,b0::c0::d0::l6::T100,b0::c0::d0::q5::T138,b0::c0::T542,[b0,d0,e0,g0,f0,e6,w0],e3::T756,c0::q1::T533] S6_32 S6_33 cS6_32 (by decide +kernel) cS6_33) (by decide +kernel) (checkRows_node (validNode table 6) 556 [h0::T667,p0::T677,b0::t3::t0::T260,b0::c0::d0::e0::g14::T0,b0::c0::r4::T352,[c0,d0,f1,e0,f0,m7,y14],c0::d0::f1::m0::T206,j2::T465] S6_34 S6_35 cS6_34 (by decide +kernel) cS6_35)) (by decide +kernel) (checkRows_node (validNode table 6) 604 [l1::j0::T462,x1::T667,h1::T719,g3::r0::T556,g3::T756,b0::c0::e0::a1::T209,b0::d0::e0::g0::c5::T46,c0::q1::T577] R6_104 R6_105 (checkRows_node (validNode table 6) 588 [l2::T770,b0::c0::d0::e0::j35::T0,b0::c0::l4::e0::T129,b0::c0::e0::p6::a1::T12,b0::c0::e0::u4::T151,b0::d0::e0::r6::b24::T0,i22::T556] S6_36 S6_37 cS6_36 (by decide +kernel) cS6_37) (by decide +kernel) (checkRows_node (validNode table 6) 621 [j0::x0::T471,j0::r0::T543,v1::T768] S6_38 S6_39 cS6_38 (by decide +kernel) cS6_39))) (by decide +kernel) (checkRows_node (validNode table 6) 700 [j0::T689,l2::c0::l4::T344,b0::c0::d1::d0::v5::T11,b0::c0::z33::T245,[b0,c0,d0,e0,g0,l21,f0],[b0,c0,d0,e0,g0,g6,i1],b0::c0::T615,c0::c2::T564,c0::d0::y4::T324] R6_110 R6_113 (checkRows_node (validNode table 6) 668 [[b0,c0,d0,e0,g0,y35,f0],b0::d0::e0::m0::T140,b0::d0::e0::s1::T189,c0::c2::T569,c0::d0::f1::T389,p0::T465] R6_108 R6_109 (checkRows_node (validNode table 6) 652 [h0::T785,p0::T686,x0::r0::T556,x0::T756,[b0,c0,d0,e0,g0,n24,f0],b0::c0::h4::T358,b0::d0::e0::T394,b0::d0::e0::g0::i6::T74,c0::d0::u0::T413,e25::T436,c0::T596] S6_40 S6_41 cS6_40 (by decide +kernel) cS6_41) (by decide +kernel) (checkRows_node (validNode table 6) 684 [j0::d0::e0::g0::T228,l0::b0::c0::d0::T128,[n0,b0,c0,d0,e0,g0,e6],p2::T661,b0::c0::d0::e0::g12::T0,c0::d0::e0::n5::T131] S6_42 S6_43 cS6_42 (by decide +kernel) cS6_43)) (by decide +kernel) (checkRows_node (validNode table 6) 733 [h0::T684,j2::T756,j0::c0::T565,b0::z0::T450,b0::w5::c0::d0::f1::T0,b0::c0::j17::T245,b0::c0::d0::h29::T85,[b0,c0,d0,e0,g0,f0,i36],b0::T785,d0::f1::e0::o2::T135,c0::f1::T386] R6_111 R6_112 (checkRows_node (validNode table 6) 716 [j0::T743,[j0,d0,e0,g0,f0,w0,o9],b0::T722,b0::h3::T440,b0::T757] S6_44 S6_45 cS6_44 (by decide +kernel) cS6_45) (by decide +kernel) (checkRows_node (validNode table 6) 749 [b0::c0::b1::T289,b0::c0::j7::T305,b0::y3::T577,f21::T758,d0::e0::m0::T420,[b0,d0,e0,g0,f0,d24]] S6_46 S6_47 cS6_46 (by decide +kernel) cS6_47)))) (by decide +kernel) (checkRows_node (validNode table 6) 893 [h1::T695,b0::v0::T450,b0::c0::d0::h29::T169,b0::c0::y4::T97,c0::d0::h5::T157] R6_122 R6_129 (checkRows_node (validNode table 6) 829 [j0::e3::T436,n1::T770,h1::T801,x0::T682,x0::T722,[b0,c0,d0,e0,g0,f0,c36],[b0,d0,e0,c4,g0,f0,m16],c0::k4::T540,c0::d0::e0::m0::T169,c0::d0::e0::q0::y0::T31,b0::e0::c4::T166] R6_118 R6_121 (checkRows_node (validNode table 6) 797 [l1::T675,j0::n0::T572,z1::T756,b0::c0::d0::e0::u6::T31,i4::c0::d1::T324,i4::T767,i4::c0::T605,[c0,d0,e0,m0,g0,f0,x31]] R6_116 R6_117 (checkRows_node (validNode table 6) 780 [b0::c0::i0::T257,[b0,c0,d0,e0,g0,f0,h31],c0::d0::e0::T402,c0::d0::m0::g0::e1::T63] S6_48 S6_49 cS6_48 (by decide +kernel) cS6_49) (by decide +kernel) (checkRows_node (validNode table 6) 813 [h0::T713,s18::b1::T522,h2::T761,[b0,d0,e0,g0,f0,w0,e17]] S6_50 S6_51 cS6_50 (by decide +kernel) cS6_51)) (by decide +kernel) (checkRows_node (validNode table 6) 861 [n9::T657,l19::T661,[b0,c0,d0,g0,f0,x5,c1],b0::i3::T572,c0::d0::k0::T364] R6_119 R6_120 (checkRows_node (validNode table 6) 845 [p14::T767,j0::c0::k0::T344,p0::T756,l2::c0::T565,b0::r0::T607,b0::y28::T436,b0::z0::c0::T403,b0::w5::c0::d0::T207,b0::r3::T561,[b0,c0,b1,e0,g0,e1,c1],[b0,c0,d0,e0,r6,g0,e5],b0::T770,b0::d0::u0::g0::y0::T59,c0::m4::T344,T766] S6_52 S6_53 cS6_52 (by decide +kernel) cS6_53) (by decide +kernel) (checkRows_node (validNode table 6) 877 [v1::c0::T550,b0::v28::T508,b0::c0::d0::f1::T113,[b0,c0,d0,e0,g0,f0,t33],b0::c0::d0::l5::T157,d0::e0::m0::T412] S6_54 S6_55 cS6_54 (by decide +kernel) cS6_55))) (by decide +kernel) (checkRows_node (validNode table 6) 957 [j0::T654,j0::T719,p0::c0::l4::T324,l2::c0::k0::T344,g3::t0::T556,s20::T661,b0::h3::T572,b0::c0::q22::T245,[b0,c0,d0,e0,g0,f0,d24],[b0,c0,d0,e0,f0,c1,m7],b0::c0::l4::T344,p9::T436] R6_125 R6_128 (checkRows_node (validNode table 6) 925 [j0::T799,n0::T664,b0::d0::T610,[b0,d0,e0,g0,f0,w1,e4],c0::d0::e0::w2::T203,c0::d0::e0::g0::q0::T30,b0::c0::T259] R6_123 R6_124 (checkRows_node (validNode table 6) 909 [j0::g3::T436,z6::T734] S6_56 S6_57 cS6_56 (by decide +kernel) cS6_57) (by decide +kernel) (checkRows_node (validNode table 6) 941 [x7::T653,s18::T712,f7::f21::T436,b0::c0::b1::T292,b0::c0::y4::T324,b0::T796,j0::T496] S6_58 S6_59 cS6_58 (by decide +kernel) cS6_59)) (by decide +kernel) (checkRows_node (validNode table 6) 989 [j0::c0::d0::e0::n5::T0,l2::T791,z6::T798,b0::z3::T572,b0::c0::d0::r24::T85,[b0,c0,d0,e0,g0,w34,f0],c0::d0::f1::T123] R6_126 R6_127 (checkRows_node (validNode table 6) 973 [l1::T681,n0::T714,b0::c0::q8::T245,b0::c0::d0::f1::T129] S6_60 S6_61 cS6_60 (by decide +kernel) cS6_61) (by decide +kernel) (checkRows_node (validNode table 6) 1006 [b0::c0::d5::T373,b0::c0::d0::e0::p34::T0,[b0,c0,d0,e0,g0,q6,k1],b0::d0::e0::g35::T189,r0::c0::d0::e0::q0::T26,[c0,d0,e0,g0,w6,r9,f0]] S6_62 S6_63 cS6_62 (by decide +kernel) cS6_63))))))
end PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloorData

namespace PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloorTop
open PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloorData PEqualNP.Outside.V_meta_112302__k12_aux.Positive PEqualNP.Outside.V_meta_112302__k12_aux.PSearch PEqualNP.Outside.V_meta_112302__k12_aux.Tree
def N0 : CT := .node (29,[b0::T742]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row0 : [b0::T742].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid0 : checkRows (validNode table 8) N0 = true := by
  exact checkRows_node (validNode table 8) 29 [b0::T742] .nil .nil (by rfl) row0 (by rfl)
def N1 : CT := .node (35,[b0::T776]) N0 .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row1 : [b0::T776].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid1 : checkRows (validNode table 8) N1 = true := by
  exact checkRows_node (validNode table 8) 35 [b0::T776] N0 .nil nodeValid0 row1 (by rfl)
def N2 : CT := .node (81,[T767]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row2 : [T767].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid2 : checkRows (validNode table 8) N2 = true := by
  exact checkRows_node (validNode table 8) 81 [T767] .nil .nil (by rfl) row2 (by rfl)
def N3 : CT := .node (64,[b0::T743]) N1 N2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row3 : [b0::T743].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid3 : checkRows (validNode table 8) N3 = true := by
  exact checkRows_node (validNode table 8) 64 [b0::T743] N1 N2 nodeValid1 row3 nodeValid2
def N4 : CT := .node (107,[b0::T783]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row4 : [b0::T783].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid4 : checkRows (validNode table 8) N4 = true := by
  exact checkRows_node (validNode table 8) 107 [b0::T783] .nil .nil (by rfl) row4 (by rfl)
def N5 : CT := .node (148,[n0::T661]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row5 : [n0::T661].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid5 : checkRows (validNode table 8) N5 = true := by
  exact checkRows_node (validNode table 8) 148 [n0::T661] .nil .nil (by rfl) row5 (by rfl)
def N6 : CT := .node (111,[h0::T661]) N4 N5
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row6 : [h0::T661].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid6 : checkRows (validNode table 8) N6 = true := by
  exact checkRows_node (validNode table 8) 111 [h0::T661] N4 N5 nodeValid4 row6 nodeValid5
def N7 : CT := .node (87,[T756]) N3 N6
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row7 : [T756].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid7 : checkRows (validNode table 8) N7 = true := by
  exact checkRows_node (validNode table 8) 87 [T756] N3 N6 nodeValid3 row7 nodeValid6
def N8 : CT := .node (307,[b0::T729]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row8 : [b0::T729].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid8 : checkRows (validNode table 8) N8 = true := by
  exact checkRows_node (validNode table 8) 307 [b0::T729] .nil .nil (by rfl) row8 (by rfl)
def N9 : CT := .node (392,[T648]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row9 : [T648].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid9 : checkRows (validNode table 8) N9 = true := by
  exact checkRows_node (validNode table 8) 392 [T648] .nil .nil (by rfl) row9 (by rfl)
def N10 : CT := .node (320,[b0::T748]) N8 N9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row10 : [b0::T748].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid10 : checkRows (validNode table 8) N10 = true := by
  exact checkRows_node (validNode table 8) 320 [b0::T748] N8 N9 nodeValid8 row10 nodeValid9
def N11 : CT := .node (482,[b0::T768]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row11 : [b0::T768].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid11 : checkRows (validNode table 8) N11 = true := by
  exact checkRows_node (validNode table 8) 482 [b0::T768] .nil .nil (by rfl) row11 (by rfl)
def N12 : CT := .node (498,[p0::T661]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row12 : [p0::T661].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid12 : checkRows (validNode table 8) N12 = true := by
  exact checkRows_node (validNode table 8) 498 [p0::T661] .nil .nil (by rfl) row12 (by rfl)
def N13 : CT := .node (491,[h1::T661]) N11 N12
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row13 : [h1::T661].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid13 : checkRows (validNode table 8) N13 = true := by
  exact checkRows_node (validNode table 8) 491 [h1::T661] N11 N12 nodeValid11 row13 nodeValid12
def N14 : CT := .node (439,[b0::T761]) N10 N13
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row14 : [b0::T761].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid14 : checkRows (validNode table 8) N14 = true := by
  exact checkRows_node (validNode table 8) 439 [b0::T761] N10 N13 nodeValid10 row14 nodeValid13
def N15 : CT := .node (305,[x0::T661]) N7 N14
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row15 : [x0::T661].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid15 : checkRows (validNode table 8) N15 = true := by
  exact checkRows_node (validNode table 8) 305 [x0::T661] N7 N14 nodeValid7 row15 nodeValid14
def N16 : CT := .node (533,[b0::T767]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row16 : [b0::T767].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid16 : checkRows (validNode table 8) N16 = true := by
  exact checkRows_node (validNode table 8) 533 [b0::T767] .nil .nil (by rfl) row16 (by rfl)
def N17 : CT := .node (670,[b0::T784]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row17 : [b0::T784].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid17 : checkRows (validNode table 8) N17 = true := by
  exact checkRows_node (validNode table 8) 670 [b0::T784] .nil .nil (by rfl) row17 (by rfl)
def N18 : CT := .node (539,[b0::T756]) N16 N17
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row18 : [b0::T756].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid18 : checkRows (validNode table 8) N18 = true := by
  exact checkRows_node (validNode table 8) 539 [b0::T756] N16 N17 nodeValid16 row18 nodeValid17
def N19 : CT := .node (758,[T717]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row19 : [T717].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid19 : checkRows (validNode table 8) N19 = true := by
  exact checkRows_node (validNode table 8) 758 [T717] .nil .nil (by rfl) row19 (by rfl)
def N20 : CT := .node (844,[j0::T661]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row20 : [j0::T661].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid20 : checkRows (validNode table 8) N20 = true := by
  exact checkRows_node (validNode table 8) 844 [j0::T661] .nil .nil (by rfl) row20 (by rfl)
def N21 : CT := .node (819,[b0::T749]) N19 N20
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row21 : [b0::T749].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid21 : checkRows (validNode table 8) N21 = true := by
  exact checkRows_node (validNode table 8) 819 [b0::T749] N19 N20 nodeValid19 row21 nodeValid20
def N22 : CT := .node (723,[b0::T763]) N18 N21
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row22 : [b0::T763].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid22 : checkRows (validNode table 8) N22 = true := by
  exact checkRows_node (validNode table 8) 723 [b0::T763] N18 N21 nodeValid18 row22 nodeValid21
def N23 : CT := .node (855,[b0::T733]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row23 : [b0::T733].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid23 : checkRows (validNode table 8) N23 = true := by
  exact checkRows_node (validNode table 8) 855 [b0::T733] .nil .nil (by rfl) row23 (by rfl)
def N24 : CT := .node (966,[b0::T744,b0::T747,b0::T779]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row24 : [b0::T744,b0::T747,b0::T779].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid24 : checkRows (validNode table 8) N24 = true := by
  exact checkRows_node (validNode table 8) 966 [b0::T744,b0::T747,b0::T779] .nil .nil (by rfl) row24 (by rfl)
def N25 : CT := .node (899,[b0::T780]) N23 N24
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row25 : [b0::T780].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid25 : checkRows (validNode table 8) N25 = true := by
  exact checkRows_node (validNode table 8) 899 [b0::T780] N23 N24 nodeValid23 row25 nodeValid24
def N26 : CT := .node (984,[b0::T758]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row26 : [b0::T758].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid26 : checkRows (validNode table 8) N26 = true := by
  exact checkRows_node (validNode table 8) 984 [b0::T758] .nil .nil (by rfl) row26 (by rfl)
def N27 : CT := .node (1015,[b0::T727]) .nil .nil
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row27 : [b0::T727].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid27 : checkRows (validNode table 8) N27 = true := by
  exact checkRows_node (validNode table 8) 1015 [b0::T727] .nil .nil (by rfl) row27 (by rfl)
def N28 : CT := .node (996,[l0::T661]) N26 N27
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row28 : [l0::T661].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid28 : checkRows (validNode table 8) N28 = true := by
  exact checkRows_node (validNode table 8) 996 [l0::T661] N26 N27 nodeValid26 row28 nodeValid27
def N29 : CT := .node (975,[b0::T728]) N25 N28
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row29 : [b0::T728].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid29 : checkRows (validNode table 8) N29 = true := by
  exact checkRows_node (validNode table 8) 975 [b0::T728] N25 N28 nodeValid25 row29 nodeValid28
def N30 : CT := .node (845,[b0::T770]) N22 N29
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row30 : [b0::T770].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid30 : checkRows (validNode table 8) N30 = true := by
  exact checkRows_node (validNode table 8) 845 [b0::T770] N22 N29 nodeValid22 row30 nodeValid29
def N31 : CT := .node (515,[b0::T777]) N15 N30
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem row31 : [b0::T777].all (validNode table 8) = true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem nodeValid31 : checkRows (validNode table 8) N31 = true := by
  exact checkRows_node (validNode table 8) 515 [b0::T777] N15 N30 nodeValid15 row31 nodeValid30
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem layerValid8 : checkRows (validNode table 8) layer8 = true := by
  exact nodeValid31
end PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloorTop

namespace PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloor
open PEqualNP.Outside.V_meta_112302__k12_aux.Positive
open PEqualNP.Outside.V_meta_112302__k12_aux.PSearch
open PEqualNP.Outside.V_meta_112302__k12_aux.Tree
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloorData
open PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloorTop
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem valid : PEqualNP.Outside.V_meta_112302__k12_aux.PSearch.Valid table := by
  intro k b ws mem
  have checked : checkRows (validNode table k) (layers k) = true := by
    simpa only [layers] using
      (check_layers (fun q => validNode table q) 8 layer4 layer5 layer6 layer8
        layerValid4 layerValid5 layerValid6 layerValid8 k)
  exact lookup_sound (validNode table k) b.val (layers k) checked ws mem
def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 10) && (cuts ws == -1) && PEqualNP.Outside.V_meta_112302__k12_aux.PSearch.run table 9 (10-ws.length) ws
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 9 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 9 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have yes := PEqualNP.Outside.V_meta_112302__k12_aux.PSearch.complete table valid hg 9 ws (10-ws.length) hnd (by omega) hl'
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),by
    simp [sz,cuts_full hg hl',yes]⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by decide +kernel
namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18446744060818407552 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem positive_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g) (hn : ∀ g ∈ gs, g.op ≠ .not)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    9 < gs.length := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  have run := compile_pos gs o hg hn adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps goal a samples.toFinset) :
      build basicOps goal b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete (Or.inl rfl) samples (by decide +kernel) (lift low run)))

namespace Right
namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 6 → Bool) : Bool :=
  (18446744069408342144 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem positive_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g) (hn : ∀ g ∈ gs, g.op ≠ .not)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    9 < gs.length := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 6) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  have run := compile_pos gs o hg hn adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps goal a samples.toFinset) :
      build basicOps goal b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete (Or.inl rfl) samples (by decide +kernel) (lift low run)))

end Right
end PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloor

namespace PEqualNP.Outside.V_meta_112302__k12_aux.Cofactor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev f := PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloor.f
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 6 f s) : 10 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := PEqualNP.Outside.V_meta_112302__k12_aux.Free.binary_lower C.gates C.output fan computes
  have le : PEqualNP.Outside.V_meta_112302__k12_aux.Floor.binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  change C.gates.length ≤ s at size
  by_contra! small
  have eq : PEqualNP.Outside.V_meta_112302__k12_aux.Floor.binaryCost C.gates = C.gates.length := by omega
  have allBin : ∀ g ∈ C.gates, PEqualNP.Outside.V_meta_112302__k12_aux.Floor.isBinary g = true := List.length_filter_eq_length_iff.mp eq
  have noNot : ∀ g ∈ C.gates, g.op ≠ .not := by
    intro g hg same
    have bin := allBin g hg
    simp [PEqualNP.Outside.V_meta_112302__k12_aux.Floor.isBinary,same] at bin
  have positive := PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloor.positive_lower C.gates C.output fan noNot computes
  omega

namespace Right
abbrev f := PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloor.Right.f
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 6 f s) : 10 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := PEqualNP.Outside.V_meta_112302__k12_aux.Free.Right.binary_lower C.gates C.output fan computes
  have le : PEqualNP.Outside.V_meta_112302__k12_aux.Floor.binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  change C.gates.length ≤ s at size
  by_contra! small
  have eq : PEqualNP.Outside.V_meta_112302__k12_aux.Floor.binaryCost C.gates = C.gates.length := by omega
  have allBin : ∀ g ∈ C.gates, PEqualNP.Outside.V_meta_112302__k12_aux.Floor.isBinary g = true := List.length_filter_eq_length_iff.mp eq
  have noNot : ∀ g ∈ C.gates, g.op ≠ .not := by
    intro g hg same
    have bin := allBin g hg
    simp [PEqualNP.Outside.V_meta_112302__k12_aux.Floor.isBinary,same] at bin
  have positive := PEqualNP.Outside.V_meta_112302__k12_aux.PositiveFloor.Right.positive_lower C.gates C.output fan noNot computes
  omega

end Right
end PEqualNP.Outside.V_meta_112302__k12_aux.Cofactor

namespace PEqualNP.Outside.V_meta_112302__k12_aux.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 7 → Bool) : Bool := (18446744073709551608 * 2 ^ 64 + 18446686903131488256 : Nat).testBit (tableIndex x)
def c : Circuit := ⟨[
  ⟨.and, [2, 3]⟩,
  ⟨.or, [5, 7]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.and, [0, 1]⟩,
  ⟨.or, [2, 10]⟩,
  ⟨.or, [5, 11]⟩,
  ⟨.or, [3, 12]⟩,
  ⟨.and, [1, 3]⟩,
  ⟨.or, [6, 14]⟩,
  ⟨.and, [13, 15]⟩,
  ⟨.or, [4, 16]⟩,
  ⟨.and, [9, 17]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computes : ∀ x : Fin 7 → Bool, c.eval (List.ofFn x) = f x := by decide +kernel
theorem upper : HasCircuitSize 7 f 12 := by
  refine ⟨c,?_,by decide +kernel,computes⟩
  simp [c,FanInTwo]
end PEqualNP.Outside.V_meta_112302__k12_aux.Upper

namespace PEqualNP.Outside.V_meta_112302__k12_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

end Transfer
end PEqualNP.Outside.V_meta_112302__k12_aux

namespace PEqualNP.Outside.V_meta_112302__k12_aux.Lower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (x : Fin 7 → Bool) : Bool := (18446744073709551608 * 2 ^ 64 + 18446686903131488256 : Nat).testBit (tableIndex x)
def swap : Fin 7 → Fin 7 := ![6,1,2,3,4,5,0]
def project : Fin 6 → Fin 6 := ![5,0,1,2,3,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 7 f7 s) : 12 ≤ s := by
  have permuted := PEqualNP.Outside.V_meta_112302__k12_aux.Transfer.relabel_size swap f7 s h
  obtain ⟨b,s',save,step⟩ := PEqualNP.Outside.V_meta_112302__k12_aux.Transfer.gate_elim_two 6
    (fun x : Fin 7 → Bool => f7 (x ∘ swap)) s
    (by refine ⟨![true,true,false,false,false,false,false],?_⟩; decide +kernel)
    (by intro b; cases b <;> refine ⟨(fun _ => false),(fun _ => true),?_⟩ <;> decide +kernel) permuted
  have rep := PEqualNP.Outside.V_meta_112302__k12_aux.Transfer.relabel_size project _ s' step
  cases b
  · have eq : (fun x : Fin 6 → Bool => f7 ((Fin.snoc (x ∘ project) false) ∘ swap)) = PEqualNP.Outside.V_meta_112302__k12_aux.Cofactor.f := funext (by decide +kernel)
    rw [eq] at rep
    have base := PEqualNP.Outside.V_meta_112302__k12_aux.Cofactor.lower s' rep
    omega
  · have eq : (fun x : Fin 6 → Bool => f7 ((Fin.snoc (x ∘ project) true) ∘ swap)) = PEqualNP.Outside.V_meta_112302__k12_aux.Cofactor.Right.f := funext (by decide +kernel)
    rw [eq] at rep
    have base := PEqualNP.Outside.V_meta_112302__k12_aux.Cofactor.Right.lower s' rep
    omega
end PEqualNP.Outside.V_meta_112302__k12_aux.Lower

theorem PEqualNP.Outside.V_meta_112302__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073709551608 * 2 ^ 64 + 18446686903131488256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073709551608 * 2 ^ 64 + 18446686903131488256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_112302__k12_aux.Upper.upper,PEqualNP.Outside.V_meta_112302__k12_aux.Lower.lower⟩
