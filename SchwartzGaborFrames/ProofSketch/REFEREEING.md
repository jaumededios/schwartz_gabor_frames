Your goal is to adversarially review a file, and look for all possible mistakes and ways the proof may break.

Check the file extremely toroughly for mistakes.

The eventual goal is to lean-verify it, and we would rather find the proof is not sound than lean-verify it.

Make a detailed report with all the issues.

Whenever your section assumes a result or definition from another section, you MUST check that the statement of the other section is being used correctly, but you need not check the proof.

Make sure the statement of each lemma contains all the necessary assumptions to be used "as a black box" by the other agents, i.e. that, assuming that the proof is correct, and the other agent has access to only statements and definitions, they will be able to ensure completeness of their task.

Save your respoonses as Sketch/Refereeing/{filename.tex}