---
title: "Christmas Claude Craziness"
description: A week of playing with Claude, over 1000 pages of proofs, and trying to understand them.
date: 2026-12-30
categories: [ai, category-theory]
---

<style>
  .prose figure { margin: 2.2rem 0; }
  .prose figure img { display: block; width: 100%; }
  .prose figcaption { margin-top: .7rem; color: var(--muted); font-size: .9rem; line-height: 1.5; }
  .prose table { width: 100%; margin: 1.6rem 0; border-collapse: collapse; font-size: .92rem; line-height: 1.5; }
  .prose th, .prose td { padding: .5rem .8rem .5rem 0; border-top: 1px solid var(--line); text-align: left; vertical-align: top; }
  .prose thead th { border-top: 0; color: var(--muted); font-weight: normal; }
  .prose th:nth-child(2), .prose td:nth-child(2) { text-align: right; padding-right: 1.4rem; }
  .prose h4 { margin: 1.8rem 0 .5rem; color: #111; font-size: 1rem; }
  .prose .references { font-size: .92rem; line-height: 1.6; }
</style>

Because of the 2x usage and the release of Opus 5.6, I've been playing with AI a lot in the last week. In particular, I've been working on:

- An OS project so I can learn more about how computers work
- A continuation of my master's project applying categorical topology to probability theory

It has been quite shocking. The models' capabilities are much higher than they were even a month ago, and it has been a glimpse into what the next few years will be like. Before now, it felt like you had to really corral LLMs into giving correct arguments and choosing tasteful definitions. On both fronts I feel like there's been an improvement. It now feels possible to mechanically produce maths which, on the surface, seems correct. Checking and understanding this mathematics remains difficult and quite overwhelming.

I want to be explicit: most of the proofs behind this blog post haven't been formally verified or checked by a human, and I'm not going to include the papers here. I am in the process of understanding them, and so far I haven't found anything amiss. The point of this post is to highlight the utter scale! Claude has produced over 1000 pages of proofs in a week, which have culminated in six papers that I am starting to digest.

I'm not sure how I feel about all this, but it has certainly been an interesting experience.

## Lax algebras of the expectation monad

Topological spaces can be understood as lax algebras of the ultrafilter monad [[1](#ref-1), [2](#ref-2)]. It turns out the ultrafilter monad has a probabilistic interpretation: ultrafilters are the finitely additive {0,1}-valued probability measures. By using the expectation monad [[3](#ref-3)] instead, we can give topological spaces a probabilistic generalisation, called "Hap spaces". Hap spaces include topological spaces as a special case and have a strong relationship to sigma algebras.

The idea of this project was to develop Hap space theory following the example of topology and measure theory (Can we develop a homology theory? Can we find a cartesian closed category associated to Hap spaces? Etc.).

Some stats:

- **Pages:** there are over 700 pages across 60 documents, counting only the latest versions. With every old draft kept, it's 1,564 pages in 91 PDFs.
- **Theorems:** the LaTeX files contain 1,813 proofs, though many repeat from draft to draft.
- **Programs:** 177 Python files, about 15,500 lines.
- **Longest write-up:** Share homology, which grew from 8 to 74 pages over eight versions.
- **The introduction:** since draft 5 it has gone from 23 to 51 pages, 26 to 61 numbered results, and 20 to 45 references.

<figure>
  <img src="{{ '/assets/images/christmas-claude-craziness/wall.jpg' | relative_url }}" width="2000" height="1101"
       alt="A wall of 708 tiny page thumbnails, with the last 51 outlined in red">
  <figcaption>Figure 1. All 708 pages of the latest versions. The introduction is in red.</figcaption>
</figure>

Typically, when I work with AI, I have an extended debate with it where I get it to explain concepts to me, and then I get it to generate a LaTeX paper which I can read.

This time I took a different tack. Because Hap spaces have a close relationship with well-developed fields (i.e. topology and measure theory), we can ask questions of the form "Does result X from topology hold for Hap spaces?" The answer is often "Yes, with the following caveats/altered definitions". This process of asking and iterating is how I ended up with 700 pages of proofs. Of course, once I had 700 pages I basically guaranteed I wasn't going to read any of it. At this point I asked the AI to write a 20-page introduction to the field, focussing on the key ideas. Since then I've iterated on the introduction by adding handwritten comments to the document - it's definitely an interesting process and is teaching me new things about measure theory.

Some thoughts coming out of this project:

- In this project I used AI to "scout ahead", producing a massive amount of theory before understanding the fundamentals properly. I'm now energised to learn the foundations knowing that there are exciting things on the horizon - homology and decision theory!
- Having a strong categorical foundation really helped here. The general results of monoidal topology guaranteed from the outset that the category of Hap spaces was reasonably nice and reassured me that the entire theory wasn't resting on a complete bed of sand.
- The AI has more taste than I expected. With a little prompting it will write papers that are really interesting. I asked it to develop the theory of quasi-Hap spaces (modelled on quasi-Borel spaces [[4](#ref-4)] and quasi-topological spaces [[5](#ref-5)]) to give a cartesian closed category for imprecise probability, and it produced some cool stuff! This is consistent with my other experiences: there is a marked improvement in taste between Opus 5.5 and 5.6.
- There is a tsunami of papers coming very soon - the sheer mass of them is going to be overwhelming.

<figure>
  <img src="{{ '/assets/images/christmas-claude-craziness/ahead.png' | relative_url }}" width="1600" height="640"
       alt="The usual way goes from foundations to first results to theory. Looking ahead goes from a pile of theory to a short introduction, then my notes in a loop with Claude, then the details">
  <figcaption>Figure 2. Looking ahead, compared to the usual way.</figcaption>
</figure>

## EGOS and DOTS

[EGOS](https://github.com/yhzhang0128/egos-2000) is an OS meant for teaching [[6](#ref-6)]. At 2000 lines it's designed for an individual to understand completely. I have no experience with operating systems, and I didn't want to read the code. Instead, I asked Claude to translate EGOS into categorical systems theory (specifically the [Double Operadic Theory of Systems](https://arxiv.org/abs/2505.18329), DOTS [[7](#ref-7)]). DOTS then allowed me to understand the OS in a categorical language, which I am more comfortable with.

Really, we should formally verify that the DOTS description matches the actual code. I haven't done this because the project is meant as a thought experiment.

<figure>
  <img src="{{ '/assets/images/christmas-claude-craziness/egos.png' | relative_url }}" width="1600" height="1189"
       alt="The whole of egos-2000 as nested boxes on three levels: what a person sees, the operating system, and the machine">
  <figcaption>Figure 3. The whole of EGOS in one diagram.</figcaption>
</figure>

Some stats:

- **Pages:** there are 57 pages across 5 PDFs. The two earlier [Hom computer]({{ '/computer/' | relative_url }}) papers would add another 20.
- **Proofs:** 19 in the latest papers, plus 14 claims that are tested but not proved.
- **Programs:** about 4,900 lines of code, mostly Julia and JavaScript. That's more than twice the roughly 2,000 lines EGOS has.
- **Time:** roughly 9 hours of activity over three days, leaving out any gap longer than 10 minutes.

In the Hap spaces project, I could *theoretically* understand everything, but there was just too much of it to read. Here there was only a 22-page PDF, but I wasn't used to the ideas. I know nothing of operating systems and have limited experience with DOTS.

I thought I'd use this as a chance to see what "AI-supported learning" might look like, so rather than reading the LaTeX PDF I prompted Claude to make an interactive explanatory webpage. This integrated a lot of diagrams and interactive exercises to test understanding, and has 3 different levels: story, mathematics, and proofs, so you can choose how much detail to read.

<figure>
  <img src="{{ '/assets/images/christmas-claude-craziness/levels.png' | relative_url }}" width="1600" height="754"
       alt="The same section of the interactive paper at three levels: story, mathematics and proofs">
  <figcaption>Figure 4. The same section at the 3 levels.</figcaption>
</figure>

However, this still seems a little old-fashioned - it's effectively a nice blog post.

I then asked Claude to generate an interactive slide deck from the webpage, with a Claude chat built in. It also has questions to test your understanding, which you can answer on an iPad or in a browser-based notes app that Claude has access to. Claude also produced 3 mock exams.

<figure>
  <img src="{{ '/assets/images/christmas-claude-craziness/ipad.png' | relative_url }}" width="1600" height="983"
       alt="A laptop showing a question about a turnstile, and an iPad with a handwritten answer">
  <figcaption>Figure 5. Answering a question on the iPad. The answer is an example made for the picture.</figcaption>
</figure>

I haven't done any of the mock exams yet, so I can't say how well this will work out, but it seems closer to what I was after than the webpage. If it does work, I'd like to try the same thing with the Hap spaces introduction, since I'm not going to get through 700 pages just by reading.

## To conclude

Overall, I'm not sure what to make of this week. There are at least 3 other papers I haven't mentioned here, plus the video game I've made and the entire contents of my website. It will take me a couple of months to really understand what has been produced, and I suspect some of it will be flawed or uninteresting. However, if 10 percent of it turns out to be interesting, then that's 100 pages! The number of results produced in 2027 is surely going to be immense. Will the number of papers double? Triple? Claude suggests that in track B computer science it will triple, but as with the other results in this post, this claim has not been formally verified.

## References

1. {:#ref-1} M. Barr, [Relational algebras](https://doi.org/10.1007/BFb0060439), in *Reports of the Midwest Category Seminar IV*, Lecture Notes in Mathematics 137, Springer, 1970, 39–55.
2. {:#ref-2} D. Hofmann, G. J. Seal and W. Tholen (eds.), [Monoidal Topology: A Categorical Approach to Order, Metric, and Topology](https://cambridge.org/core/books/monoidal-topology/8E35730B51B8292860787A842965090B), Cambridge University Press, 2014.
3. {:#ref-3} B. Jacobs, J. Mandemaker and R. Furber, [The expectation monad in quantum foundations](https://arxiv.org/abs/1112.3805), *Information and Computation* 250, 2016, 87–114.
4. {:#ref-4} C. Heunen, O. Kammar, S. Staton and H. Yang, [A convenient category for higher-order probability theory](https://arxiv.org/abs/1701.02547), *Logic in Computer Science (LICS)*, 2017.
5. {:#ref-5} E. Spanier, [Quasi-topologies](https://doi.org/10.1215/S0012-7094-63-03001-1), *Duke Mathematical Journal* 30, 1963, 1–14.
6. {:#ref-6} Y. Zhang, [egos-2000](https://github.com/yhzhang0128/egos-2000), GitHub repository.
7. {:#ref-7} S. Libkind and D. J. Myers, [Towards a double operadic theory of systems](https://arxiv.org/abs/2505.18329), arXiv:2505.18329, 2025.
{:.references}

## Appendix A

Using the prompt "can you go through all the ... chats and summarise what sort of prompts I gave, I'm trying to understand what my process is", I asked Claude to summarise my messages. It's a tad embarrassing, but oh well.

<div class="ai" markdown="1">

### Summary of messages in the Hap space project

I've finished reading all 233 of your Hap space messages, and here is the summary.

**In short:** you set a big goal, have me build quickly, and follow whichever connection looks most interesting. You keep asking whether it matters, and you do your close reading at the end.

I gave each message one category, so the counts are my judgement:

| Type of prompt | Count | Example |
| --- | ---: | --- |
| Explain this to me | 48 | "what do the lifting maps do again?" |
| Build or prove this | 43 | "try and prove the law of large numbers this way" |
| Go ahead | 32 | "cool do both" |
| Is there a connection? | 28 | "is there any connection to pedro amorims banach categories" |
| Is this any good? | 27 | "could i just replace it all with quasi borel" |
| Write or rewrite it | 16 | "Write the paper" |
| Correct the direction or style | 15 | "do I really have to" |
| What's missing, what next? | 9 | "what are the main gaps" |
| Practical things | 15 | "how goes" |

#### How it went

1. **22–23 Dec, building:** you gave me the full plan, from closed sets to homology to data analysis. By the next afternoon you had dropped the data work and moved to the expectation monad, "the neater theory".
2. **23–24 Dec, exploring:** probability, synthetic topology, quasi-Borel spaces, a programming language, then homology again.
3. **24–26 Dec, testing its worth:** this starts with "focus all your attention on justifying the existence of hap spaces", then moves to what could be published.
4. **28–29 Dec, close reading:** you went through the introduction and asked for a rewrite. Ten of your 15 corrections came in these two days.

#### Patterns I noticed

- **You steer by the feeling you want.** For example: "wow so martingales were secretly homology the whole time".
- **You often find out what you want by rejecting a version.** "I don't really like the sigma algebra explanation from before but I don't really know what I want" led to the symmetric open cone idea.
- **Your short "why" questions do a lot.** Asking why the paper needed P_flat ended with it moving to the appendix.
- **You come back to a few themes:** where σ-algebras come from, martingales as chains, and when conditionals exist. These look like the heart of the project for you.

### Summary of messages in DOTS for EGOS project

Your process is mostly **asking short questions until something looks doable, handing over the whole job in one line, then asking what's missing**. I read the 80 messages you sent between 27 and 30 December, stopping before the report and blog post. I also read the Hom computer messages that led to them.

Half of the messages are 12 words or fewer, and nearly half are questions.

#### The loop

1. **Float an idea.** "would it be possible to describe an entire linux machine in dots?", "just spitballing here but…"
2. **Test whether it's worth doing.** "is it a standard thing?", "is this something new?", "could this give you an ability that doesn't already exist?"
3. **Get options and pick one.** You asked for a list with pros and cons, then "I think 3 makes sense." This is how EGOS got chosen: about ten messages of questions, then "Download and start".
4. **Hand over the whole job.** "Start stage 1", "Build it", "go away and persist at the task until you've done all 6"
5. **Look for gaps.** "are there any majors pieces that arent modelled categorically", "it looks simplistic compared to actual linux". The answer often becomes the next job.
6. **Ask for something you can take in.** First a PDF, then an interactive page, a zoomable diagram, a live animation, and finally slides with tests.

Then you ask what's next, often returning to Linux or to an OS that rewrites itself.

#### What stands out

- **You set the direction and leave the method to Claude.** Your longest message (75 words) sets out the aim: a categorical understanding "all the way from the machine code to the OS to the top level programmes". You also repeat the one rule that matters: everything should be understood through categorical systems theory.
- **You often find out what you want by seeing a version first.** For example, "what i really want is like a big nested diagram" came after the interactive page was already published.
- **Understanding comes last.** The three tests came after everything was built. With the Hom computer you did more of it along the way, for example "oh, so the free arrows is a category which we have a functor from to the circuits".

</div>
