Your first goal is to split this paper into easily-digestable chunks.

These chunks should be in different files, and be imported by a "main.tex" file.

You can be generous with the amount of chunks as long as you are not splitting material that is very closely related. For example, you should not split a proof of a theorem. Section-wise, you may do so if you think sections are too long. In general, the sections should be as self-contained as possible.

Whenever a theorem is used in a result, the theorem must be explicitly cited using a \ref label.

You should split the bibliography into a separate file, and import it in the main.tex file.

At the end, you will have a document structure of the form

Sketch/main.tex Sketch/Bibliography.tex Sketch/Parts/...