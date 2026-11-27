import MindFormal.Run.A699Shared.NativeWait
import MindFormal.Chapters.Ch06.A699Shared.ContinuingPassage
import MindTag
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section

/-- 11.13.4; L699 G12 check. P: a complete native run, the physical
zero-only activity floor, and a fixed positive norm of each sought
coordinate's literal finite-source loading row. Its direction may depend
on the full state. C: almost surely every thought becomes raw-aware,
indeed visits above its bar arbitrarily late; its first raw-awareness
time has finite mean, with an explicit geometric tail bound. The finite
group shares one probability-one event. The normalized original row is
proved Brownian, and independent unit-interval forcing trials give the
tail without freezing or restarting any writer, clock, return or world.
All entering nonnegative activities and finite levels are covered,
including an initially aware thought or a zero bar. This is individual
raw awareness, with no simultaneous quorum, recognition, focus or
overt-act conclusion. It does not tag SI6/SI7 or the SF recruitment
clauses; those are separate consumers of the still-in-progress G12
construction. Supplied steps: none. -/
@[clause "11.13" 4]
theorem result_11_13_4_L699 :
    (type_of% (@native_continuing_awareness)) ∧
    (type_of% (@all_native_continuing_awareness)) ∧
    (type_of% (@native_wait_geometric)) ∧
    (type_of% (@native_wait_mean)) :=
  ⟨@native_continuing_awareness, @all_native_continuing_awareness,
    @native_wait_geometric, @native_wait_mean⟩

end
end MindFormal.A699Shared
