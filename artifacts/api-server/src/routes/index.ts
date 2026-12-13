import { Router, type IRouter } from "express";
import healthRouter from "./health";
import authRouter from "./auth";
import { pool } from "@workspace/db";
import { requireAuth } from "../middlewares/auth";
// @ts-ignore Pure ESM shared with the isolated protocol harness.
import { productionV2 } from "./auth-v2-pool.mjs";
import usersRouter from "./users";
import roomsRouter from "./rooms";
import messagesRouter from "./messages";
import keysRouter from "./keys";
import statsRouter from "./stats";
import leadsRouter from "./leads";
import identityCodesRouter from "./identity-codes";
import timeRouter from "./time";
import versionRouter from "./version";
import errorLogsRouter from "./error-logs";

const router: IRouter = Router();

router.use(healthRouter);
router.use("/auth/v2", productionV2(pool,requireAuth));
router.use(authRouter);
router.use(usersRouter);
router.use(roomsRouter);
router.use(messagesRouter);
router.use(keysRouter);
router.use(statsRouter);
router.use(leadsRouter);
router.use(identityCodesRouter);
router.use(timeRouter);
router.use(versionRouter);
router.use(errorLogsRouter);

export default router;
